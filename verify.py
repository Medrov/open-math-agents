"""Check the A071524 residue archive or replay the bundled Lean proofs."""
import argparse
import gzip
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from math import isqrt
from pathlib import Path


ROOT = Path(__file__).resolve().parent
FC_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
R2 = "OMA.R_OeisA71524_conjecture1_R2"
FINAL = "Astra71524.Order2561"
RESULTS = {
    "Through2561": [f"{FINAL}.{name}" for name in
                    ("interval", "public_branches", "rank_floor", "orders", "order_2555", "two_tests_iff")],
    "BranchPartners": ["Astra71524.BranchPartners.either_branch"],
    "ConsecutiveZeros": ["Astra71524.ConsecutiveZeros.third_zero"],
}


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def block_residue(n, p):
    size = n // 2
    start = 3 if n % 2 else 1
    rows = [[int(prime((2*i + start)**2 + (2*j + 2)**2))
             for j in range(size)] for i in range(size)]
    det = 1
    for k in range(size):
        pivot = next((i for i in range(k, size) if rows[i][k] % p), None)
        if pivot is None:
            return 0
        if pivot != k:
            rows[k], rows[pivot] = rows[pivot], rows[k]
            det = -det
        row = rows[k]
        det = det * row[k] % p
        inv = pow(row[k], -1, p)
        for i in range(k + 1, size):
            factor = rows[i][k] * inv % p
            if factor:
                dst = rows[i]
                for j in range(k + 1, size):
                    dst[j] = (dst[j] - factor * row[j]) % p
    return det


def check_data():
    folder = ROOT / "computation/gpu-search"
    summary = json.loads((folder / "results-200001.json").read_text(encoding="utf-8"))
    raw = gzip.decompress((folder / "certificates-200001.txt.gz").read_bytes())
    digest = hashlib.sha256(raw).hexdigest()
    if digest != summary["uncompressed_sha256"]:
        raise ValueError("Residue archive checksum mismatch")
    rows = raw.splitlines()
    if len(rows) != 200001 - 29 + 1:
        raise ValueError("Incomplete archive")
    moduli = set()
    for n, line in enumerate(rows, start=29):
        order, p, residue = map(int, line.split())
        if order != n or not 0 < residue < p:
            raise ValueError(f"Invalid entry at order {n}")
        moduli.add(p)
        if n <= 121 and block_residue(n, p) != residue:
            raise ValueError(f"Fresh block determinant disagrees at order {n}")
    if not all(prime(p) for p in moduli):
        raise ValueError("Nonprime modulus")
    print(f"{len(rows)} consecutive entries, {len(moduli)} primes, 93 small determinants recomputed.")
    print(f"Uncompressed SHA-256 {digest}")


def output(args, cwd, env=None):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True, encoding="utf-8").strip()


def pinned(fc):
    for folder, expected in ((fc, FC_REV), (fc / ".lake/packages/mathlib", MATHLIB_REV)):
        head = output(["git", "rev-parse", "HEAD"], folder)
        if head != expected:
            raise ValueError(f"Expected {expected} in {folder}, found {head}")


def build_order(targets):
    ordered = []
    def visit(module):
        if module in ordered:
            return
        src = (ROOT / "lean" / f"{module}.lean").read_text(encoding="utf-8-sig")
        for dep in re.findall(r"^(?:public\s+)?import\s+(\S+)", src, re.M):
            if not dep.startswith(("Mathlib.", "FormalConjectures.", "Lean.", "Std.")):
                visit(dep)
        ordered.append(module)
    for module in targets:
        visit(module)
    return ordered


def check_lean(mode, fc):
    pinned(fc)
    subprocess.run(["lake", "build", "FormalConjectures.OEIS.«71524»"], cwd=fc, check=True)
    library_path = output(["lake", "env", sys.executable, "-c",
                           "import os; print(os.environ['LEAN_PATH'])"], fc)
    prefix = Path(output(["lake", "env", "lean", "--print-prefix"], fc))
    suffix = ".exe" if os.name == "nt" else ""
    lean = prefix / "bin" / f"lean{suffix}"
    checker = prefix / "bin" / f"leanchecker{suffix}"
    if "version 4.33.1," not in output([lean, "--version"], fc):
        raise ValueError("This package was checked with Lean 4.33.1")
    with tempfile.TemporaryDirectory(prefix="a071524-") as tmp:
        work = Path(tmp)
        lib = work / "lib"
        lib.mkdir()
        paths = [str((fc / part).resolve()) for part in library_path.split(os.pathsep) if part]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(lib)] + paths), LEAN_NUM_THREADS="1")
        if mode == "lemma":
            source = work / "BoundaryReduction.lean"
            source.write_bytes((ROOT / "reductions/OeisA71524.conjecture1.R2.lean").read_bytes())
            modules = [source]
            goals = {"BoundaryReduction": [f"{R2}.main", f"{R2}.necessary"]}
        else:
            goals = RESULTS
            modules = [ROOT / "lean" / f"{n}.lean" for n in build_order(goals)]
        for source in modules:
            name = source.stem
            print(f"Checking {name}", flush=True)
            subprocess.run([lean, "-j1", "-DElab.async=false", f"--root={source.parent}",
                            "-o", lib / f"{name}.olean", source], env=env, cwd=fc, check=True)
            subprocess.run([checker, "-v", name], env=env, cwd=fc, check=True)
        names = [decl for group in goals.values() for decl in group]
        audit = work / "Audit.lean"
        audit.write_text("\n".join(f"import {module}" for module in goals)
                         + "\n\n/-! Axiom audit of the public results. -/\n"
                         + "\n".join(f"#print axioms {name}" for name in names) + "\n", encoding="utf-8")
        result = output([lean, "-j1", audit], fc, env)
        print(result)
        found = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result))
        if set(found) != set(names) or any(set(v.split(", ")) - ALLOWED for v in found.values()):
            raise ValueError("Missing audit or unexpected axiom")
        print(f"Replayed {len(modules)} module(s) and audited {len(names)} public declaration(s).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["data", "lemma", "results"])
    parser.add_argument("--fc", type=Path, help="pinned formal-conjectures checkout")
    args = parser.parse_args()
    if args.mode == "data":
        check_data()
    elif args.fc:
        check_lean(args.mode, args.fc.resolve())
    else:
        parser.error("Lean replay needs --fc path/to/formal-conjectures")


if __name__ == "__main__":
    main()
