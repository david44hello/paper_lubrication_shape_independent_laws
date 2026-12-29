#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Conservative source-hygiene and build check for LubricationLaws.
set -euo pipefail

project_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)

scan_sources() {
    local source_dir=$1 status=0 failed=0
    [[ -d "$source_dir" ]] || { echo "ERROR: missing source directory: $source_dir" >&2; return 2; }
    # Scan all Lean files outside .lake/.git; RegistryChallenge.lean is checked separately
    # because it intentionally holds the open-proof challenge statements for Comparator.
    (cd "$source_dir" && rg --hidden --no-ignore -n -w --glob '*.lean' \
        --glob '!.lake/**' --glob '!.git/**' --glob '!RegistryChallenge.lean' \
        'sorry|admit|sorryAx|native_decide|implemented_by|extern|unsafe|debug[.]skipKernelTC|csimp' .) || status=$?
    if (( status == 0 )); then
        echo 'ERROR: proof hole or forbidden construct found in Lean proof sources.' >&2
        failed=1
    elif (( status != 1 )); then
        return "$status"
    fi
    status=0
    (cd "$source_dir" && rg --hidden --no-ignore -n -w --glob '*.lean' \
        --glob '!.lake/**' --glob '!.git/**' 'axiom' .) || status=$?
    if (( status == 0 )); then
        echo 'ERROR: custom axiom declaration found in Lean sources.' >&2
        failed=1
    elif (( status != 1 )); then
        return "$status"
    fi
    if [[ -f "$source_dir/RegistryChallenge.lean" ]]; then
        status=0
        (cd "$source_dir" && rg -n -w \
            'admit|sorryAx|native_decide|implemented_by|extern|unsafe|debug[.]skipKernelTC|csimp' \
            RegistryChallenge.lean) || status=$?
        if (( status == 0 )); then
            echo 'ERROR: forbidden construct found in RegistryChallenge.lean.' >&2
            failed=1
        elif (( status != 1 )); then
            return "$status"
        fi
    fi
    return "$failed"
}

run_tests() (
    local fixture
    fixture=$(mktemp -d "${TMPDIR:-/tmp}/lubrication_check_test.XXXXXX")
    trap 'rm -rf "$fixture"' EXIT
    mkdir -p "$fixture/LubricationLaws"
    printf 'theorem good : True := True.intro\n' > "$fixture/LubricationLaws/Basic.lean"
    scan_sources "$fixture" || return 1
    local bad
    for bad in 'theorem h : True := by sorry' 'theorem h : True := by admit' \
        'axiom bad : True' 'def x := sorryAx' 'example : True := by native_decide' \
        '@[implemented_by f] def g := 1' '@[extern "c"] opaque f : Nat' \
        'unsafe def u := 1' 'set_option debug.skipKernelTC true' \
        '@[csimp] theorem c : True := True.intro'; do
        printf '%s\n' "$bad" > "$fixture/LubricationLaws/Basic.lean"
        if scan_sources "$fixture" >/dev/null 2>&1; then
            echo "TEST FAILED: accepted $bad" >&2
            return 1
        fi
    done
    echo "check.sh self-test PASSED"
)

case "${1:-}" in
    --test)
        run_tests
        ;;
    --scan-only)
        scan_sources "$project_dir"
        echo "SOURCE SCAN PASSED"
        ;;
    "")
        scan_sources "$project_dir"
        echo "SOURCE SCAN PASSED"
        (cd "$project_dir" && lake build LubricationLaws RegistrySolution && lake env lean PrintAxioms.lean)
        echo "ALL CHECKS PASSED"
        ;;
    *)
        echo "Usage: $0 [--scan-only | --test]" >&2
        exit 2
        ;;
esac
