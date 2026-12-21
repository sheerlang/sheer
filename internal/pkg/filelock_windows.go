//go:build windows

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

const (
	errSharingViolation syscall.Errno = 32
	errLockViolation    syscall.Errno = 33
)

// AcquireFileLock acquires a crash-safe, process-exclusive OS kernel lock on
// lockPath using Windows CreateFile with dwShareMode = 0 (zero unsafe).
func AcquireFileLock(ctx context.Context, lockPath string) (func(), error) {
	if err := os.MkdirAll(filepath.Dir(lockPath), 0o755); err != nil {
		return nil, WrapError(CodePkgGit, lockPath, "failed to create lock directory", err)
	}
	pathPtr, err := syscall.UTF16PtrFromString(lockPath)
	if err != nil {
		return nil, WrapError(CodePkgGit, lockPath, "invalid lock file path", err)
	}

	backoff := 10 * time.Millisecond
	const maxBackoff = 100 * time.Millisecond

	for {
		handle, err := syscall.CreateFile(
			pathPtr,
			syscall.GENERIC_READ|syscall.GENERIC_WRITE,
			0, // exclusive: dwShareMode = 0
			nil,
			syscall.OPEN_ALWAYS,
			syscall.FILE_ATTRIBUTE_NORMAL,
			0,
		)
		if err == nil {
			var once sync.Once
			unlock := func() {
				once.Do(func() {
					_ = syscall.CloseHandle(handle)
				})
			}
			return unlock, nil
		}

		if !errors.Is(err, errSharingViolation) && !errors.Is(err, errLockViolation) {
			return nil, WrapError(CodePkgGit, lockPath, fmt.Sprintf("failed to acquire file lock %q", lockPath), err)
		}

		timer := time.NewTimer(backoff)
		select {
		case <-ctx.Done():
			timer.Stop()
			return nil, WrapError(CodePkgGit, lockPath, fmt.Sprintf("timed out waiting for file lock %q", lockPath), ctx.Err())
		case <-timer.C:
		}
		backoff *= 2
		if backoff > maxBackoff {
			backoff = maxBackoff
		}
	}
}
