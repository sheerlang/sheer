package vir_test

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/pkg"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/vir"
)

func TestWave0_P02_LinkedClosureLowering(t *testing.T) {
	t.Run("reachable external const AoRTE and broken ensures emit VCs; unreachable external emits zero VCs", func(t *testing.T) {
		rootSrc := `module app.service.main

import ext.used.{checkedAdd, BOOM}

pub fn run(x: Int32) -> Int32
    requires x >= 0 && x <= 10
{
    let _ = BOOM
    return checkedAdd(x)
}
`
		usedExtSrc := `module ext.used

pub const BOOM: Int32 = 1 / 0

pub fn checkedAdd(x: Int32) -> Int32
    requires x >= 0
    ensures result > x
{
    return x
}

pub actor ExtVault(limit: Int32)
    requires limit >= 0
{
    state bal: Int32 = 0
    invariant self.bal >= 0

    @exclusive
    pub fn read(self) -> Int32 {
        return self.bal
    }
}
`
		unusedExtSrc := `module ext.unused

pub const UNUSED_BOOM: Int32 = 1 / 0

pub fn badUnused(x: Int32) -> Int32
    ensures result > 0
{
    return -1
}
`
		prog := sir.CheckFiles(nil, []*sir.FileInput{
			{RelPath: "src/service/main.sheer", Source: rootSrc, Layer: ""},
		}, sir.CheckOptions{
			ExternalInputs: []*sir.FileInput{
				{RelPath: "packages/ext/used.sheer", Source: usedExtSrc, Package: "ext.used", IsExternal: true},
				{RelPath: "packages/ext/unused.sheer", Source: unusedExtSrc, Package: "ext.unused", IsExternal: true},
			},
		})
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("unexpected SIR errors: %v", prog.Diagnostics)
		}

		vprog := vir.Lower(prog, vir.LowerOptions{})
		if cst.HasErrors(vprog.Diagnostics) {
			t.Fatalf("unexpected VIR errors: %v", vprog.Diagnostics)
		}

		var usedConstDivZero, usedFnEnsures, usedActorInit bool
		var unusedVCCount int
		for _, vc := range vprog.VCs {
			switch vc.Module {
			case "ext.used":
				if vc.DeclName == "const.BOOM" && vc.Kind == vir.VCAORTEDivZero {
					usedConstDivZero = true
				}
				if vc.DeclName == "checkedAdd" && vc.Kind == vir.VCEnsures {
					usedFnEnsures = true
				}
				if vc.DeclName == "ExtVault.init" && vc.Kind == vir.VCActorInit {
					usedActorInit = true
				}
			case "ext.unused":
				unusedVCCount++
			}
		}

		if !usedConstDivZero {
			t.Fatalf("expected VC-AORTE-DIVZERO for reachable external const ext.used.BOOM")
		}
		if !usedFnEnsures {
			t.Fatalf("expected VC-ENSURES for reachable external fn ext.used.checkedAdd")
		}
		if !usedActorInit {
			t.Fatalf("expected L2 VC-ACTOR-INIT for reachable external actor ext.used.ExtVault")
		}
		if unusedVCCount != 0 {
			t.Fatalf("expected 0 VCs for unreachable external module ext.unused, got %d", unusedVCCount)
		}

		// Wave 3 (P1-10): Default L3 emits an honest SkippedDependency stub for reachable
		// external actors (while L2 verifies VC-ACTOR-INIT/INV), and VerifyDeps lowers full L3.
		foundStub := false
		for _, am := range vprog.Actors {
			if am.Module == "ext.used" {
				if !am.SkippedDependency || !am.IsDependency {
					t.Fatalf("expected external actor ext.used.ExtVault to be SkippedDependency stub in default mode, got %+v", am)
				}
				foundStub = true
			}
		}
		if !foundStub {
			t.Fatalf("expected SkippedDependency ActorMachine stub for reachable external actor ext.used.ExtVault")
		}
	})

	t.Run("examples/service/15 reaches packages/ext/postgres.sheer cleanly", func(t *testing.T) {
		root := filepath.Join("..", "..")
		prog, _, err := pkg.CheckDir(root, pkg.LoadOptions{})
		if err != nil {
			t.Fatalf("pkg.CheckDir failed: %v", err)
		}
		if cst.HasErrors(prog.Diagnostics) {
			t.Fatalf("SIR errors on examples: %v", prog.Diagnostics)
		}
		linked := sir.LinkedModules(prog, sir.LinkOptions{})
		foundPg := false
		for _, m := range linked {
			if m.Path == "ext.postgres" {
				foundPg = true
				break
			}
		}
		if !foundPg {
			t.Fatalf("expected ext.postgres in sir.LinkedModules(examples)")
		}
		vprog := vir.Lower(prog, vir.LowerOptions{})
		if cst.HasErrors(vprog.Diagnostics) {
			t.Fatalf("VIR diagnostics on examples with ext.postgres: %v", vprog.Diagnostics)
		}
	})
}

func TestWave0_P01_ResolvedRefsQualifiedConstUnfolding(t *testing.T) {
	libSrc := `module lib.limits

pub const MAX_VAL: Int32 = 42
pub const TAG: String = "ok"
`
	appSrc := `module app.domain.check

import lib.limits.{TAG}

pub fn bounded(x: Int32) -> Int32
    requires x >= 0 && x <= lib.limits.MAX_VAL
    ensures result <= 42
{
    let msg = "${TAG}-${lib.limits.TAG}"
    let _ = msg
    return x
}
`
	prog := sir.CheckFiles(nil, []*sir.FileInput{
		{RelPath: "lib/limits.sheer", Source: libSrc, Layer: ""},
		{RelPath: "app/check.sheer", Source: appSrc, Layer: ""},
	}, sir.CheckOptions{})
	if cst.HasErrors(prog.Diagnostics) {
		t.Fatalf("unexpected SIR errors: %v", prog.Diagnostics)
	}
	vprog := vir.Lower(prog, vir.LowerOptions{})
	if cst.HasErrors(vprog.Diagnostics) {
		t.Fatalf("unexpected VIR errors: %v", vprog.Diagnostics)
	}
	found42 := false
	for _, vc := range vprog.VCs {
		if vc.Module == "app.domain.check" && vc.Kind == vir.VCEnsures {
			if strings.Contains(vc.Script, "42") {
				found42 = true
			}
		}
	}
	if !found42 {
		t.Fatalf("expected qualified const lib.limits.MAX_VAL (42) to unfold via ResolvedRefs into VC script")
	}
}
