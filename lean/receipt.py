"""Write the Q14 receipt after a successful build, or verify it in place."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

MODULES = ("Octahedron", "Face", "Volume", "Transfer", "StrictTransfer", "Residual")
ROOTS = [f"Octa.{m}" for m in MODULES]
SOURCES = [f"src/Octa/{m}.lean" for m in MODULES]
PARTS = ("olean", "olean.private", "olean.server", "ir", "ir.sig")
OUTPUTS = [f"build/Octa/{m}.{ext}" for m in MODULES for ext in PARTS]
LOGS = ("build.log", "audit.log", "leanchecker.log")
BIN = Path.home() / ".local/share/left-to-solve/elan/toolchains/leanprover--lean4---v4.37.1/bin"
MATHLIB = Path.home() / "Desktop/Projects/math/palomar-batch-d-20261230/erdos558/.lake/packages/mathlib"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
AUDIT_SHA = "6a52db15c76b2e7327a025d50ae90efb25fc42e95fb92633eff812ae9390a269"


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def check_audit():
    require(digest("Audit.lean") == AUDIT_SHA, "Audit.lean differs from the staged list")
    names = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M)
    rows = Path("audit.log").read_text().splitlines()
    require(len(rows) == len(names) == len(set(names)) == 32, "Expected 32 distinct audit results")
    for name, row in zip(names, rows):
        prefix = f"'{name}' depends on axioms: ["
        if row == f"'{name}' does not depend on any axioms":
            continue
        require(row.startswith(prefix) and row.endswith("]"), f"Unexpected audit result for {name}")
        require(set(row[len(prefix):-1].split(", ")) <= STANDARD, f"Nonstandard dependency for {name}")
    return len(names)


def make_receipt():
    version = subprocess.check_output([BIN / "lean", "--version"], text=True, timeout=15).strip()
    require(version.startswith("Lean (version 4.37.1,"), "Wrong Lean toolchain")
    revision = subprocess.check_output(
        ["git", "--no-optional-locks", "-C", MATHLIB, "rev-parse", "HEAD"], text=True, timeout=15
    ).strip()
    require((MATHLIB / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1",
            "Mathlib toolchain mismatch")
    require(set(Path("src/Octa").iterdir()) == set(map(Path, SOURCES)), "Unexpected source list")
    forbidden = re.compile(r"\b(sorry|admit|axiom|unsafe|partial|implemented_by|extern|native_decide|set_option)\b")
    for file in SOURCES + ["Audit.lean"]:
        source = Path(file).read_text()
        require(not forbidden.search(source), f"Disallowed keyword in {file}")
        if file in SOURCES:
            require(source.startswith("module\n"), f"Missing module header in {file}")

    expected = [version, "[flags] -t0 -j2 -DwarningAsError=true"]
    expected += [f"[compile] {root}" for root in ROOTS] + ["[audit] Audit.lean"]
    require(Path("build.log").read_text().splitlines() == expected, "Unexpected compiler diagnostics")
    count = check_audit()
    replay = []
    for root in ROOTS:
        replay.extend([f"=== leanchecker -v {root} ===", f"replaying {root}", "status 0"])
    require(Path("leanchecker.log").read_text().splitlines() == replay, "Replay evidence mismatch")

    require(list(Path("build").iterdir()) == [Path("build/Octa")], "Unexpected build directory")
    require(set(Path("build/Octa").iterdir()) == set(map(Path, OUTPUTS)), "Unexpected module outputs")
    for file in OUTPUTS:
        require(Path(file).is_file() and Path(file).stat().st_size > 0, f"Missing object {file}")
    return {
        "lean_version": version,
        "lean_sha256": digest(BIN / "lean"),
        "leanchecker_sha256": digest(BIN / "leanchecker"),
        "mathlib_shared_cache": "palomar-batch-d (shared Lean v4.37.1 Mathlib cache)",
        "mathlib_revision": revision,
        "sources_sha256": {p: digest(p) for p in SOURCES + ["Audit.lean"]},
        "build_sha256": digest("build.sh"),
        "receipt_script_sha256": digest("receipt.py"),
        "artifacts_sha256": {p: digest(p) for p in OUTPUTS},
        "build_bytes": sum(Path(p).stat().st_size for p in OUTPUTS),
        "logs_sha256": {p: digest(p) for p in LOGS},
        "theorem_count": count,
        "all_standard_axioms": True,
        "leanchecker_roots": ROOTS,
        "leanchecker_roots_passed": len(ROOTS),
    }


if __name__ == "__main__":
    os.chdir(Path(__file__).resolve().parent)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="generate receipt after a clean build")
    args = parser.parse_args()
    receipt = make_receipt()
    data = json.dumps(receipt, indent=2) + "\n"
    require("/Users/" not in data, "Absolute user path in receipt")
    target = Path("receipt.json")
    if args.write:
        target.write_text(data)
    require(target.read_text() == data, "Receipt does not match current sources, binaries, outputs or logs")
    print(f"Receipt verified for {receipt['theorem_count']} declarations and {len(ROOTS)} replayed roots")
