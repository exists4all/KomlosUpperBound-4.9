#!/usr/bin/env python3
"""
Safely find and remove superseded/redundant temporary files in KomlosUpperBound-4.9.

Usage (from project root):
    python3 scripts/clean_redundant.py            # dry-run (prints plan only)
    python3 scripts/clean_redundant.py --delete   # actually remove files
"""
from pathlib import Path
import re
import shutil
import sys

ROOT = Path(".").resolve()
CERT_DIR = ROOT / "Main" / "Numeric" / "Cert"
SCRIPTS_DIR = ROOT / "scripts"

# Candidate redundant Lean modules inside Main/Numeric/Cert/
REDUNDANT_CERT_PATTERNS = [
    "R2A_*.lean",
    "R2B_*.lean",
    "ZBatch.lean",
    "ZBatch_*.lean",
    "CheckRows_*.lean",
    "LVal_*.lean",
    "*.bak",
]

# Candidate redundant helper/backup entries inside scripts/
REDUNDANT_SCRIPT_PATTERNS = [
    "old_r2",
    "*.lean.bak",
    "gen_zcols.lean",
    "split_r2.py",
]

IMPORT_RE = re.compile(r"^\s*import\s+(Main(?:\.[A-Za-z0-9_']+)*)", re.MULTILINE)


def path_to_mod(p: Path) -> str:
    rel = p.relative_to(ROOT).with_suffix("")
    return ".".join(rel.parts)


def mod_to_lake_artifacts(mod: str) -> list[Path]:
    rel = Path(*mod.split("."))
    out = []
    lib_base = ROOT / ".lake" / "build" / "lib" / "lean" / rel
    for ext in (".olean", ".olean.private", ".olean.server", ".ilean", ".trace", ".hash"):
        out.append(lib_base.with_suffix(ext))
    ir_base = ROOT / ".lake" / "build" / "ir" / rel
    for ext in (".c", ".c.o", ".setup.json", ".trace", ".hash"):
        out.append(ir_base.with_suffix(ext))
    return [x for x in out if x.exists()]


def main():
    do_delete = "--delete" in sys.argv

    if not CERT_DIR.is_dir():
        print(f"ERROR: Run this script from the project root (missing {CERT_DIR}).")
        sys.exit(1)

    # 1. Collect candidate redundant files in Main/Numeric/Cert/
    candidates: set[Path] = set()
    for pat in REDUNDANT_CERT_PATTERNS:
        for p in CERT_DIR.glob(pat):
            if p.is_file():
                candidates.add(p.resolve())

    # 2. Import-safety check across ALL kept .lean files (Main/ + Main.lean)
    all_lean: list[Path] = []
    if (ROOT / "Main.lean").is_file():
        all_lean.append((ROOT / "Main.lean").resolve())
    all_lean.extend(p.resolve() for p in (ROOT / "Main").rglob("*.lean"))

    kept_lean = [p for p in all_lean if p not in candidates]
    imported_by: dict[str, list[str]] = {}
    for kp in kept_lean:
        txt = kp.read_text(encoding="utf-8", errors="ignore")
        for mod in IMPORT_RE.findall(txt):
            imported_by.setdefault(mod, []).append(str(kp.relative_to(ROOT)))

    safe_delete_lean: list[Path] = []
    blocked_lean: list[tuple[Path, list[str]]] = []
    for p in sorted(candidates):
        if p.suffix == ".lean":
            mod = path_to_mod(p)
            users = imported_by.get(mod, [])
            if users:
                blocked_lean.append((p, users))
                continue
        safe_delete_lean.append(p)

    # 3. Collect redundant files/dirs in scripts/
    script_targets: list[Path] = []
    if SCRIPTS_DIR.is_dir():
        seen: set[Path] = set()
        for pat in REDUNDANT_SCRIPT_PATTERNS:
            for p in SCRIPTS_DIR.glob(pat):
                rp = p.resolve()
                if rp not in seen:
                    seen.add(rp)
                    script_targets.append(rp)
        script_targets.sort()

    # 4. Collect matching stale .lake build artifacts
    lake_targets: list[Path] = []
    for p in safe_delete_lean:
        if p.suffix == ".lean":
            lake_targets.extend(mod_to_lake_artifacts(path_to_mod(p)))

    # 5. Report
    print(f"=== {'DELETE' if do_delete else 'DRY-RUN'} REPORT ===")
    print(f"\n[1] Superseded Lean/bak files in Main/Numeric/Cert/: {len(safe_delete_lean)}")
    for p in safe_delete_lean:
        print(f"  - {p.relative_to(ROOT)}")

    if blocked_lean:
        print(f"\n[!] BLOCKED (still imported by a kept file!): {len(blocked_lean)}")
        for p, users in blocked_lean:
            print(f"  ! {p.relative_to(ROOT)}  <-- imported by: {', '.join(users)}")
        print("  (Replace R2All.lean with the R2FastTheory version first, then re-run.)")

    print(f"\n[2] Redundant scripts/backups: {len(script_targets)}")
    for p in script_targets:
        suffix = "/" if p.is_dir() else ""
        print(f"  - {p.relative_to(ROOT)}{suffix}")

    print(f"\n[3] Stale .lake/build artifacts for deleted modules: {len(lake_targets)}")

    # 6. Execute if --delete
    if do_delete:
        for p in safe_delete_lean:
            p.unlink(missing_ok=True)
        for p in script_targets:
            if p.is_dir():
                shutil.rmtree(p)
            else:
                p.unlink(missing_ok=True)
        for p in lake_targets:
            p.unlink(missing_ok=True)
        print("\nDeleted all safe redundant items listed above.")
    else:
        print("\nNothing was deleted. Re-run with `--delete` to execute.")

    # 7. Show clean active directory overview for Main/Numeric/Cert/
    remaining = sorted(
        p.name for p in CERT_DIR.iterdir()
        if p.is_file() and (not do_delete and p.resolve() not in safe_delete_lean or do_delete)
    )
    print(f"\nClean active files in Main/Numeric/Cert/ ({len(remaining)} files):")
    for name in remaining:
        print(f"  * {name}")


if __name__ == "__main__":
    main()
