"""Reads the declaration dump of `tools/browser/build.py` for the checks in this folder.

The dump is written twice, as `decls.json` (not committed, large) and as `decls.json.gz` (committed
at checkpoints). `find` gives the newer one of the two; `load` reads either; `changed` lists the
Lean files that are no longer those from which the dump was made."""

import gzip
import hashlib
import json
from pathlib import Path

NAME = Path("tools") / "browser" / "out" / "decls.json"


def find(repo, given=None):
    """The file to read: `given`, or the newer one of the two copies in the repository."""
    if given:
        return Path(given)
    plain = Path(repo) / NAME
    packed = plain.with_name(plain.name + ".gz")
    there = [p for p in (plain, packed) if p.is_file()]
    return max(there, key=lambda p: p.stat().st_mtime) if there else plain


def load(path):
    path = Path(path)
    if path.suffix == ".gz":
        return json.loads(gzip.decompress(path.read_bytes()).decode("utf-8"))
    return json.loads(path.read_text(encoding="utf-8"))


def changed(repo, meta):
    """The source files that have changed, or are gone, since the dump was made."""
    repo = Path(repo)
    return [f for f, digest in sorted(meta.get("sources", {}).items())
            if not (repo / f).is_file()
            or hashlib.sha256((repo / f).read_bytes()).hexdigest() != digest]
