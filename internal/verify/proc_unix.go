//go:build !windows

package verify

import (
	"io"
	"os/exec"
	"syscall"
	"time"
)

func configureSolverCmd(cmd *exec.Cmd) {
	if cmd == nil {
		return
	}
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.WaitDelay = 500 * time.Millisecond
}

func killProcessTree(cmd *exec.Cmd, closers ...io.Closer) {
	if cmd != nil && cmd.Process != nil {
		pid := cmd.Process.Pid
		if pid > 0 {
			_ = syscall.Kill(-pid, syscall.SIGKILL)
		}
		_ = cmd.Process.Kill()
	}
	for i := 0; i < len(closers); i++ {
		if closers[i] != nil {
			_ = closers[i].Close()
		}
	}
	if cmd != nil && cmd.Process != nil {
		_ = cmd.Wait()
	}
}

func resolveSolverPathOS(kind SolverKind, lookedUp string) string {
	_ = kind
	return lookedUp
}
