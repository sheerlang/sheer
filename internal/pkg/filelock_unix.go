//go:build !windows

package pkg

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sync"
	"syscall"
	"time"
)

// AcquireFileLock acquires a crash-safe, process-exclusive OS kernel lock on
// lockPath using POSIX flock(LOCK_EX|LOCK_NB) with bounded context-aware retry
// (zero unsafe).
func AcquireFileLock(ctx context.Context, lockPath string) (func(), error) {
	if err := os.MkdirAll(filepath.Dir(lockPath), 0o755); err != nil {
		return nil, WrapError(CodePkgGit, lockPath, "failed to create lock directory", err)
	}
	f, err := os.OpenFile(lockPath, os.O_CREATE|os.O_RDWR, 0o600)
	if err != nil {
		return nil, WrapError(CodePkgGit, lockPath, fmt.Sprintf("failed to open lock file %q", lockPath), err)
	}

	backoff := 10 * time.Millisecond
	const maxBackoff = 100 * time.Millisecond

	for {
		err := syscall.Flock(int(f.Fd()), syscall.LOCK_EX|syscall.LOCK_NB)
		if err == nil {
			var once sync.Once
			unlock := func() {
				once.Do(func() {
					_ = syscall.Flock(int(f.Fd()), syscall.LOCK_UN)
					_ = f.Close()
				})
			}
			return unlock, nil
		}

		if !errors.Is(err, syscall.EWOULDBLOCK) && !errors.Is(err, syscall.EAGAIN) && !errors.Is(err, syscall.EINTR) {
			_ = f.Close()
			return nil, WrapError(CodePkgGit, lockPath, fmt.Sprintf("failed to acquire file lock %q", lockPath), err)
		}

		timer := time.NewTimer(backoff)
		select {
		case <-ctx.Done():
			timer.Stop()
			_ = f.Close()
			return nil, WrapError(CodePkgGit, lockPath, fmt.Sprintf("timed out waiting for file lock %q", lockPath), ctx.Err())
		case <-timer.C:
		}
		backoff *= 2
		if backoff > maxBackoff {
			backoff = maxBackoff
		}
	}
}
