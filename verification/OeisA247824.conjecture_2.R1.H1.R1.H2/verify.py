"""Check the archived reports and proof tree, or replay them with the official Lean checker."""

import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def verified_bytes(path, sha256):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != sha256:
        raise ValueError(f"SHA-256 mismatch for {path}")
    return data


def validate_report(node, report):
    problem = node["problem"]
    reduction = problem.endswith(".R1")
    target = problem.rsplit(".", 1)[0] if reduction else problem
    parent = target.rsplit(".", 1)[0]
    theorem = "OMA.R_" + problem.replace(".", "_") + ".main" if reduction else "OMA.solution"
    expected = {
        "problem": problem, "type": "reduction" if reduction else "step",
        "file": ("reductions/" if reduction else "proofs/") + problem + ".lean",
        "imports": "OMAReductions.R_" + parent.replace(".", "_"), "needsReduction": parent,
        "theorem": theorem, "ok": True, "verdict": "accepted", "errors": []
    }
    if any(report.get(key) != value for key, value in expected.items()):
        raise ValueError(f"Checker verdict or theorem mismatch for {problem}")
    audit = re.findall(r"'" + re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]*)\]", report["log"])
    if len(audit) != 1 or not set(map(str.strip, audit[0].split(","))) <= AXIOMS:
        raise ValueError(f"Unexpected axiom audit for {problem}")
    if node["file"] != expected["file"]:
        raise ValueError(f"File mismatch for {problem}")
    return [f"{problem}.H{k}" for k in range(1, len(report.get("hypotheses", [])) + 1)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", nargs="?", const="all", metavar="PROBLEM_ID",
                        help="run the official checker on all nodes, or on one named node")
    args = parser.parse_args()
    manifest = json.loads((HERE / "manifest.json").read_bytes())
    for name, sha256 in manifest["pinned_files"].items():
        verified_bytes(ROOT / name, sha256)
    nodes = {node["problem"]: node for node in manifest["nodes"]}
    if len(nodes) != len(manifest["nodes"]):
        raise ValueError("Duplicate node in the manifest")
    visited = []

    def visit(target):
        candidates = [node for name in (target, target + ".R1") if (node := nodes.get(name))]
        if len(candidates) != 1:
            raise ValueError(f"Expected one proof or reduction of {target}")
        node = candidates[0]
        problem = node["problem"]
        source = verified_bytes(ROOT / node["file"], node["source_sha256"])
        receipt = verified_bytes(HERE / "receipts" / (problem + ".json"), node["receipt_sha256"])
        children = validate_report(node, json.loads(receipt))
        if problem.endswith(".R1"):
            definitions = re.findall(rb"^def (H[0-9]+)\s*:\s*Prop\s*:=", source, re.MULTILINE)
            if not children or children != [problem + "." + name.decode() for name in definitions]:
                raise ValueError(f"Unmatched child in reduction {problem}")
        elif children:
            raise ValueError(f"Unexpected hypotheses in terminal proof {problem}")
        visited.append(problem)
        for child in children:
            visit(child)

    visit(manifest["target"])
    if set(visited) != set(nodes) or len(visited) != len(nodes):
        raise ValueError("The manifest contains an unreachable or repeated node")
    reductions = sum(name.endswith(".R1") for name in visited)
    print(f"Verified {reductions} reductions and {len(visited) - reductions} terminal proofs "
          f"for {manifest['target']} against their archived reports.", flush=True)
    if args.replay is None:
        return
    if args.replay != "all" and args.replay not in nodes:
        parser.error("Use an exact proof or reduction ID from manifest.json.")
    with tempfile.TemporaryDirectory() as temp:
        out = Path(temp) / "verdict.json"
        for name in visited if args.replay == "all" else [args.replay]:
            print(f"Checking {name}", flush=True)
            subprocess.run(["bash", "tools/check.sh", nodes[name]["file"], str(out)],
                           cwd=ROOT, check=True)
            verified = json.loads(out.read_bytes())
            archived = json.loads((HERE / "receipts" / (name + ".json")).read_bytes())
            if validate_report(nodes[name], verified) != validate_report(nodes[name], archived):
                raise ValueError(f"The replay produced different hypotheses for {name}")
            if verified.get("hypotheses") != archived.get("hypotheses"):
                raise ValueError(f"The replay changed the hypothesis statements for {name}")
            print(f"Accepted {name}", flush=True)


if __name__ == "__main__":
    main()
