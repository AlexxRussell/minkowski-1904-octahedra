# Independent Replay Summary: I-14 (`octa14mf77`)

Date: 30 December 2026

## 1. Provenance and Archived SHA-256 Verification
- `results.sha256`: 8 / 8 OK.
- `parallel/SHA256SUMS`: 16 / 16 OK.
- `complete-check/inputs.sha256`: 17 / 17 OK.
- `rect/slim.sha256`: 85 / 85 OK (84 Lean modules plus `parts`).
- `rect/inputs.sha256`: OK.

## 2. Clean-Room Byte-for-Byte Replays
- `parallel/replay.sh --parallel-only` (C++17 UBSan + Python): passed in `18s`, exact line-by-line match on all 35 translative lines (`corner` 101,169, `primary` 56,261 and 2,333, `arc` 7,147, `real` 8 trees totaling 8,489,820 nodes, redundant 80k integer/C++ backend, `controls.py`, and `equality.py` 8 star patterns / 2,255 extra-center checks).
- `synthesis/replay.sh` (C++17 `-Wall -Wextra -Werror -fsanitize=undefined` + Python): passed in `57s`, byte-for-byte match to `synthesis/verification.log` (`tails`, `tails_wide`, `controls.py`, `routes.py`, `core.py`, `bands.py`, `angles.py`, `kernel.py`, `sparse.py`, `wide.py`, `bonus.py`, `assembly.py`, `shell`, `shell_wide`, `independent.py`).
- `generic/` (`flux.cpp` C++20 UBSan + `mathpy recount.py` + `combine.py`): exact `cmp` match on `cover.txt`, `cover.log`, `recount.log`, `exact_combo.log` (`721` direction boxes, `22` distance intervals).
- `cluster/replay.sh`: exact match to `cluster/verification.log`.
- `flow/replay.sh`: exact match to `flow/checked.log` (`300` exact flow instances).

## 3. Optimization-Safe `-B -O` Verification (`run_o_safe.py`)
AST import hook rewrites every bare `assert` to unconditional `if not cond: raise RuntimeError(...)` under `python3 -B -O`:
- `parallel/controls.py` (`29` asserts), `parallel/equality.py` (`4` asserts): `O_SAFE_PASS`.
- `synthesis/controls.py` (`24`), `routes.py` (`41`), `assembly.py` (`1`), `kernel.py` (`8`), `bands.py` (`22`), `wide.py` (`13`), `bonus.py` (`43`), `angles.py` (`3`), `core.py` (`8`), `sparse.py` (`12`): `O_SAFE_PASS`.
- `cluster/controls.py` (`43`), `flow/check_flow.py` (`5`), `generic/recount.py` (`0` bare asserts, `mathpy -B -O`): `O_SAFE_PASS`.
- `generic/combine.py`: explicitly calls `need(__debug__, ...)` and correctly raises `ValueError` under `-O` (passes under `-B`).

## 4. Supporting Lean Certificates
- **Stock Lean `v4.37.1` `module` mode (`lean437/`):** 6 modules (`Octa.{Octahedron,Face,Volume,Transfer,StrictTransfer,Residual}`), 32 audited declarations, strict standard axioms, `leanchecker -v` on all 6 roots (see `lean/receipt.json`).
- **Stock Lean `4.33.1` pure-`Init` `rect/` certificate (read-only archive):** 84 modules compressing the general rectangular search from 8,489,820 to 20,239 nodes (`kernel-fresh.log` status `0`, axioms within `{propext, Quot.sound}`).
- **Stock Lean `4.33.1` 12-tree audit (`box-audit-mf`, read-only archive):** 8,656,730 nodes, 0 unresolved boxes, exact integer slacks; recorded `S_i > 0` strictness note folded into the manuscript.
