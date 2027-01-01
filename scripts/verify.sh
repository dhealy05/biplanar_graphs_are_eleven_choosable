#!/usr/bin/env bash
set -euo pipefail

# Verify the Lean 4 formalization of:
#   "Every Biplanar Graph Is 11-Choosable:
#    A Bound of Eleven Colors for the Earth-Moon Problem"
#
# Usage:
#   ./scripts/verify.sh                      # Build EarthMoon & Solution + verify foundational axioms
#   ./scripts/verify.sh --comparator         # Also run clean-room `lake comparator` (Linux bubblewrap)
#   ./scripts/verify.sh --comparator-unsandboxed  # Run `lake comparator --inadvisably-no-sandbox` (macOS)

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_DIR="${REPO_ROOT}/lean"

RUN_COMPARATOR=0
COMPARATOR_SANDBOX_FLAG=()
for arg in "$@"; do
  case "$arg" in
    --comparator)
      RUN_COMPARATOR=1
      ;;
    --comparator-unsandboxed)
      RUN_COMPARATOR=1
      COMPARATOR_SANDBOX_FLAG=("--inadvisably-no-sandbox")
      ;;
    *)
      echo "Unknown option: $arg" >&2
      echo "Usage: $0 [--comparator | --comparator-unsandboxed]" >&2
      exit 2
      ;;
  esac
done

echo "==> [1/3] Checking Challenge/Solution separation..."
if grep -R -E '^[[:space:]]*import[[:space:]]+Challenge(\b|\.)' "${LEAN_DIR}"/*.lean "${LEAN_DIR}/EarthMoon" >/dev/null 2>&1; then
  echo "ERROR: Solution/EarthMoon imports Challenge!" >&2
  exit 1
fi
CHALL_IMPORTS="$(grep -E '^[[:space:]]*import[[:space:]]+' "${REPO_ROOT}/Challenge.lean" | tr -d '[:space:]')"
if [[ "${CHALL_IMPORTS}" != "importEarthMoon.Defs" ]]; then
  echo "ERROR: Challenge.lean must import only EarthMoon.Defs (found: ${CHALL_IMPORTS})" >&2
  exit 1
fi
echo "    OK: Challenge.lean imports only EarthMoon.Defs, and lean/ never imports Challenge."

echo "==> [2/3] Building EarthMoon and Solution (Lean $(cat "${LEAN_DIR}/lean-toolchain"))..."
cd "${LEAN_DIR}"
if [[ ! -d ".lake/packages/mathlib" ]]; then
  echo "    Fetching precompiled Mathlib cache..."
  lake exe cache get
fi
lake build EarthMoon Solution

echo "==> [3/3] Auditing transitive axioms of both public theorems..."
AXIOM_OUT="$(lake env lean --stdin <<'LEAN'
import Solution
#print axioms EarthMoon.biplanar_cap10_survival
#print axioms EarthMoon.biplanar_eleven_choosable_and_colorable
LEAN
)"
echo "${AXIOM_OUT}"

python3 - "${AXIOM_OUT}" <<'PY'
import re, sys

out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = [
    "EarthMoon.biplanar_cap10_survival",
    "EarthMoon.biplanar_eleven_choosable_and_colorable",
]
for thm in expected:
    m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out)
    if not m:
        sys.exit(f"ERROR: Missing axiom report for {thm}")
    axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
    extra = axioms - allowed
    if extra:
        sys.exit(f"ERROR: {thm} uses disallowed axioms: {sorted(extra)}")
print("    OK: Both public theorems depend only on [propext, Classical.choice, Quot.sound].")
PY

if [[ "${RUN_COMPARATOR}" -eq 1 ]]; then
  echo "==> [4/4] Running clean-room lake comparator against Challenge.lean..."
  STAGE_DIR="$(mktemp -d "${TMPDIR:-/tmp}/earth-moon-comparator.XXXXXX")"
  trap 'rm -rf "${STAGE_DIR}"' EXIT

  cp "${LEAN_DIR}/lean-toolchain" "${LEAN_DIR}/lakefile.toml" "${LEAN_DIR}/lake-manifest.json" "${STAGE_DIR}/"
  cp "${LEAN_DIR}/EarthMoon.lean" "${LEAN_DIR}/Solution.lean" "${STAGE_DIR}/"
  cp -R "${LEAN_DIR}/EarthMoon" "${STAGE_DIR}/EarthMoon"
  cp "${REPO_ROOT}/Challenge.lean" "${STAGE_DIR}/Challenge.lean"
  cp "${REPO_ROOT}/comparator.json" "${STAGE_DIR}/comparator.json"

  cat >> "${STAGE_DIR}/lakefile.toml" <<'TOML'

[[lean_lib]]
name = "Challenge"
allowNonModules = true
TOML

  (
    cd "${STAGE_DIR}"
    lake comparator --config comparator.json --json ${COMPARATOR_SANDBOX_FLAG[@]+"${COMPARATOR_SANDBOX_FLAG[@]}"}
  )
fi

echo "==> Verification succeeded."
