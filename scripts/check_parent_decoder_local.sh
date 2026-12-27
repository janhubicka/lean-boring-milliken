#!/usr/bin/env bash
# Check this Lean-core-only proof without a Mathlib cache or a GitHub runner.
set -euo pipefail
cd "$(dirname "$0")/.."

version=$(lean --version)
case "$version" in
  *"version 4.35.0-rc3"*"commit 470d5ce1400764999581fd26d5d72b00d990b0f4"*) ;;
  *) printf 'Unexpected Lean toolchain: %s\n' "$version" >&2; exit 1 ;;
esac

build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
mkdir -p "$build_dir/BoringMilliken"
for module in OrderedSafety Paths LongMaps EndpointPaths ParentDecoderUniqueness; do
  LEAN_PATH="$build_dir" lean -o "$build_dir/BoringMilliken/$module.olean" \
    "BoringMilliken/$module.lean"
done
LEAN_PATH="$build_dir" lean scripts/CheckParentDecoderUniqueness.lean > "$build_dir/axioms.txt"
python3 scripts/check_axiom_report.py scripts/CheckParentDecoderUniqueness.lean "$build_dir/axioms.txt"
cat "$build_dir/axioms.txt"
printf 'PASS: parent-decoder uniqueness checked locally.\n'
