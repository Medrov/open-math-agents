"""Compare every requested theorem's kernel axiom report to the standard allow-list."""
from pathlib import Path
import re
import sys

file, report = (Path(p).read_text(encoding="utf-8") for p in sys.argv[1:])
names = re.findall(r"(?m)^#print axioms (\S+)$", file)
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    theorem = re.escape(name)
    if re.search(rf"'{theorem}' does not depend on any axioms", report):
        continue
    found = re.search(rf"'{theorem}' depends on axioms: \[([^\]]*)\]", report)
    if not found or {axiom.strip() for axiom in found[1].split(",")} - allowed:
        raise ValueError(f"missing or unexpected axiom report for {name}")
print(f"Kernel audit passed for {len(names)} declarations.")
