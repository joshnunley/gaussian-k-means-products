"""Recompute all interval witnesses, with negative tests and no network."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def check(ok, message):
    if not ok:
        raise ValueError(message)


def run(command, cwd, failure=None):
    p = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"), text=True)
    if failure is None:
        check(p.returncode == 0, p.stdout)
        return p.stdout
    check(p.returncode != 0 and failure in p.stdout, "negative control failed: " + repr(command))


def rebuild(dest, article=None):
    if article:
        fragment = (ROOT/"table.txt").read_text()
        check(article.read_text().count(fragment) == 1, "article table mismatch")
        print("Article table matches cert/table.txt exactly")
    compiler = os.environ.get("CXX", "g++")
    flags = [compiler, "-std=c++17", "-fno-fast-math", "-ffp-contract=off"]
    source = str(ROOT/"gapcheck.cpp")
    py = [sys.executable, "-I", "-B"]
    check(not (dest/"cpp.log").exists(), "use a new output directory")
    dest.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(prefix="five-centers-arithmetic-") as d:
        binary = str(Path(d)/"gapcheck")
        run(flags + ["-O3", source, "-o", binary], d)
        (dest/"cpp.log").write_text(run([binary], d))
        (dest/"python.log").write_text(run(py + [str(ROOT/"certifygap.py")], d))
        result = run(py + [str(ROOT/"bridge.py")], dest)
        (dest/"bridge.log").write_text(result)
        print(result, end="")
        for flag in ("-DNDEBUG", "-ffast-math"):
            run(flags + [flag, "-fsyntax-only", source], d,
                failure="This certificate needs assertions")
        for script in ("certifygap.py", "bridge.py"):
            run(py + ["-O", str(ROOT/script)], d, failure="ValueError: Assertions required")
        print("PASS C++ guards, both Python optimization guards and table mutation")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path)
    parser.add_argument("--article", type=Path)
    args = parser.parse_args()
    rebuild(args.dest.resolve(), args.article)
