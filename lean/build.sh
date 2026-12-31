#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

export ELAN_HOME="$HOME/.local/share/left-to-solve/elan"
export PATH="$ELAN_HOME/toolchains/leanprover--lean4---v4.37.1/bin:$PATH"
MATH="$HOME/Desktop/Projects/math"
PKGS="$MATH/palomar-batch-d-20261230/erdos558/.lake/packages"
SLOT="$MATH/orch47/lean_ops/compile_slot.sh"
MEM="$MATH/orch47/lean_ops/memguard.sh"
export LEAN_PATH="$PWD/build"
for package in mathlib batteries aesop Qq proofwidgets importGraph LeanSearchClient plausible; do
  LEAN_PATH="$LEAN_PATH:$PKGS/$package/.lake/build/lib/lean"
done

modules=(Octahedron Face Volume Transfer StrictTransfer Residual)
flags=(-t0 -j2 -DwarningAsError=true)
mkdir -p build/Octa
# Clear only the generated outputs for this suite, including private proofs.
rm -f receipt.json
for m in "${modules[@]}"; do
  rm -f "build/Octa/$m".{olean,olean.private,olean.server,ir,ir.sig}
done

lean --version | tee build.log
echo "[flags] ${flags[*]}" | tee -a build.log
for m in "${modules[@]}"; do
  echo "[compile] Octa.$m" | tee -a build.log
  "$SLOT" -- "$MEM" -- lean "${flags[@]}" -R src -o "build/Octa/$m.olean" \
    "src/Octa/$m.lean" 2>&1 | tee -a build.log
done

echo "[audit] Audit.lean" | tee -a build.log
"$SLOT" -- "$MEM" -- lean "${flags[@]}" Audit.lean > audit.log 2>&1

: > leanchecker.log
for m in "${modules[@]}"; do
  root="Octa.$m"
  echo "=== leanchecker -v $root ===" | tee -a leanchecker.log
  rc=0
  leanchecker -v "$root" >> leanchecker.log 2>&1 || rc=$?
  echo "status $rc" >> leanchecker.log
  if ((rc != 0)); then exit "$rc"; fi
done

python3 -B receipt.py --write
echo "ALL OK"
