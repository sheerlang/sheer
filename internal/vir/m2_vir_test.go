package vir_test

import (
	"testing"

	"github.com/sheerlang/sheer/internal/cst"
	"github.com/sheerlang/sheer/internal/sir"
	"github.com/sheerlang/sheer/internal/stdembed"
	"github.com/sheerlang/sheer/internal/vir"
)

func TestM2VIR_SupportsHostOpParity(t *testing.T) {
	if vir.SupportsHostOp(stdembed.HostOpNone) {
		t.Fatalf("SupportsHostOp(HostOpNone) must be false")
	}
	ops := stdembed.AllHostABIOps()
	if len(ops) != 18 {
		t.Fatalf("expected 18 closed Host ABI v1 ops, got %d", len(ops))
	}
	for _, op := range ops {
		if !vir.SupportsHostOp(op.ID) {
			t.Errorf("SupportsHostOp(%s) = false, want true", op.ID.String())
		}
	}
	if vir.SupportsHostOp(stdembed.HostOpID(len(ops) + 1)) {
		t.Fatalf("SupportsHostOp(%d) must be false", len(ops)+1)
	}
}

func TestM2VIR_LowerStdModuleRandomVacuityTaggedWithHostOp(t *testing.T) {
	prog := sir.CheckFiles(nil, nil, sir.CheckOptions{})
	if cst.HasErrors(prog.Diagnostics) {
		t.Fatalf("SIR check of embedded std failed: %+v", prog.Diagnostics)
	}
	randMod := prog.CanonicalModule("std.random")
	if randMod == nil || !randMod.IsEmbeddedStd() {
		t.Fatalf("expected embedded std.random module in prog")
	}
	vp := vir.LowerStdModule(prog, randMod, vir.LowerOptions{})
	if cst.HasErrors(vp.Diagnostics) {
		t.Fatalf("LowerStdModule(std.random) returned diagnostics: %+v", vp.Diagnostics)
	}
	foundVac := false
	for _, vc := range vp.VCs {
		if vc != nil && vc.Kind == vir.VCVacuity && vc.HostOp == stdembed.HostOpRandomNextBytes {
			foundVac = true
		}
	}
	if !foundVac {
		t.Fatalf("expected VC-VACUITY tagged with HostOpRandomNextBytes for std.random, got %d VCs", len(vp.VCs))
	}
}
