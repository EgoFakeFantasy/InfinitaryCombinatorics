#!/bin/sh
# Linux/macOS entry point for the same verification used by CI.
set -eu
if ! command -v pwsh >/dev/null 2>&1; then
    printf '%s\n' 'PowerShell (pwsh) is required; this script runs verify.ps1.' >&2
    exit 127
fi
repo_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)
exec pwsh -NoLogo -NoProfile -File "$repo_dir/verify.ps1" "$@"
