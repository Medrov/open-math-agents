"""Recompute every ordered coefficient and every density test in the 881 witness."""
import ast
from collections import Counter
import re
from pathlib import Path

file = Path(__file__).resolve().parents[1] / "lean" / "Witness.lean"
source = file.read_text(encoding="utf-8")
items = ast.literal_eval(re.search(r"def digits : List ℕ :=\s*(\[[^\]]+\])", source)[1])
assert len(items) == len(set(items)) == 71
counts = Counter(a+b for a in items for b in items)
assert all(1 <= counts[n] <= 8 for n in range(882))
heavy = 0
for n in range(882):
    if n >= 6:
        assert n <= 1024 * 11**4 * heavy
    heavy += counts[n] >= 6
assert heavy == 313 and counts[882] == 10
print("71 summands, 882 covered targets, 313 six-rich targets, R(882) = 10")
