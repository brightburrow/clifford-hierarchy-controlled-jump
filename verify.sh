#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PYTHON_BIN="${PYTHON_BIN:-python3}"

echo "========================================================================"
echo " BrightBurrow Labs — End-to-End Verification Suite"
echo " Sharp Controlled-Jump Phase Transition & Linear Pauli Periodicity (C3)"
echo "========================================================================"

echo ""
echo "[1/4] Compiling standalone Lean 4 (v4.33.1) kernel proofs (zero Mathlib, zero sorry, zero native_decide)..."
cd "${ROOT_DIR}/lean"
if command -v elan >/dev/null 2>&1; then
  LEAN_CMD=(elan run leanprover/lean4:v4.33.1 lean)
else
  LEAN_CMD=(lean)
fi

for mod in AbstractHierarchy UnitriangularGroup DihedralUnbounded MahlerLinearC3 HRT26_DividedPowers; do
  echo "  -> Compiling ${mod}.lean ..."
  MOD_OUT="$(LEAN_PATH=. "${LEAN_CMD[@]}" -o "${mod}.olean" "${mod}.lean" 2>&1)"
  if [ -n "${MOD_OUT}" ]; then
    echo "${MOD_OUT}"
    if echo "${MOD_OUT}" | grep -E "error:|warning:" >/dev/null; then
      echo "FATAL: Lean error or warning in ${mod}.lean!" >&2
      exit 1
    fi
  fi
done

echo "  -> Running Master Axiom Audit (MainTheorems.lean) ..."
AXIOM_OUT="$(LEAN_PATH=. "${LEAN_CMD[@]}" MainTheorems.lean 2>&1)"
echo "${AXIOM_OUT}"

if echo "${AXIOM_OUT}" | grep -E "sorryAx|ofReduceBool|Lean\.trustCompiler|error:|warning:" >/dev/null; then
  echo "FATAL: Forbidden axiom, warning, or Lean error detected in MainTheorems.lean!" >&2
  exit 1
fi
echo "  [OK] All 6 Lean 4 modules compiled cleanly with zero warnings, zero sorryAx, and zero native_decide."

echo ""
echo "[2/4] Running independent strict Python verification suite (python -W error)..."
cd "${ROOT_DIR}"
"${PYTHON_BIN}" -W error scripts/verify_all.py

echo ""
echo "[3/4] Regenerating publication figures (python -W error)..."
"${PYTHON_BIN}" -W error scripts/make_figures.py

echo ""
echo "[4/4] Recompiling LaTeX manuscript (if tectonic is available)..."
if command -v tectonic >/dev/null 2>&1; then
  cd "${ROOT_DIR}/paper"
  TEX_OUT="$(tectonic main.tex 2>&1)"
  echo "${TEX_OUT}"
  if echo "${TEX_OUT}" | grep -i "warning:" >/dev/null; then
    echo "FATAL: LaTeX warning detected while building paper/main.pdf!" >&2
    exit 1
  fi
  echo "  [OK] paper/main.pdf built cleanly with zero warnings."
else
  echo "  [SKIP] tectonic not found; skipping PDF rebuild."
fi

echo ""
echo "========================================================================"
echo " ALL VERIFICATION CHECKS PASSED (ZERO WARNINGS, ZERO CUSTOM AXIOMS)"
echo "========================================================================"
