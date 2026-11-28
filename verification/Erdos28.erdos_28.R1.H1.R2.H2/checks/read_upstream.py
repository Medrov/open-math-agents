"""Read four fixed upstream sources locally, with a pinned public download fallback."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from urllib.request import urlopen

revision = "4c2860a69b4aa49c7e2541a0825f7b38c2722471"
inputs = {
    "reductions/Erdos28.erdos_28.R1.lean": "a4845d9f7508d8264b4cbf17d5bc46efa9f6c790",
    "reductions/Erdos28.erdos_28.R1.H1.R2.lean": "0da5eac9385f71e8364cf20b6b06e3c9f03b0fd9",
    "reductions/Erdos28.erdos_28.R1.H1.R1.lean": "f37465289c3325aa5618472f63ce4f7d89401ea2",
    "proofs/Erdos28.erdos_28.R1.H1.R1.H1.lean": "82b24fe6c17ce9add9b356ddcc57804f17197938",
}
repo, target = map(Path, sys.argv[1:])
for name, blob in inputs.items():
    local = subprocess.run(["git", "-C", str(repo), "show", f"{revision}:{name}"], capture_output=True)
    if local.returncode == 0:
        data = local.stdout
    else:
        with urlopen(f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{revision}/{name}",
                     timeout=45) as response:
            data = response.read()
    git_hash = subprocess.check_output(["git", "hash-object", "--stdin"], input=data).decode().strip()
    if git_hash != blob:
        raise ValueError(f"unexpected upstream content for {name}")
    dest = ("OMAReductions/R_" + Path(name).stem.replace(".", "_") + ".lean"
            if name.startswith("reductions/") else "PublishedFirstSix.lean")
    (target / dest).write_bytes(data)
    print(f"{sha256(data).hexdigest()}  {dest}", flush=True)
