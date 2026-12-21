//go:build windows

package verify

import (
	"context"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"time"
)

func configureSolverCmd(cmd *exec.Cmd) {
	if cmd == nil {
		return
	}
	cmd.WaitDelay = 500 * time.Millisecond
}

func killProcessTree(cmd *exec.Cmd, closers ...io.Closer) {
	if cmd != nil && cmd.Process != nil {
		pid := cmd.Process.Pid
		if pid > 0 {
			ctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
			tk := exec.CommandContext(ctx, "taskkill", "/T", "/F", "/PID", strconv.Itoa(pid))
			_ = tk.Run()
			cancel()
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
	if lookedUp == "" {
		return ""
	}
	lower := strings.ToLower(filepath.ToSlash(lookedUp))
	if strings.Contains(lower, "/mise/shims/") {
		ctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
		out, err := exec.CommandContext(ctx, "mise", "which", string(kind)).Output()
		cancel()
		if err == nil {
			resolved := strings.TrimSpace(string(out))
			if resolved != "" {
				if info, statErr := os.Stat(resolved); statErr == nil && !info.IsDir() {
					return resolved
				}
			}
		}
	}
	return lookedUp
}
