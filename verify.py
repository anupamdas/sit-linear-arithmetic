"""Rebuild all local Lean modules and run the dependency, axiom and index checks."""
import argparse
import concurrent.futures as cf
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LIBS = ("SIT", "Blocks", "Bridge", "Rank", "Pair", "Modal", "Bound", "Equiv")
CLIENTS = ("Delivery", "Audit")


def sources():
    paths = {p.parent.name + "." + p.stem: p for r in LIBS for p in Path(r).glob("*.lean")}
    paths.update({c: Path(c + ".lean") for c in CLIENTS})
    deps = {}
    for name, path in paths.items():
        imports = re.findall(r"^import\s+([A-Za-z0-9._]+)", path.read_text(encoding="utf-8"), re.M)
        deps[name] = {m for m in imports if m.split(".")[0] in LIBS + CLIENTS}
        for m in deps[name]:
            if m not in paths:
                raise SystemExit(f"Missing local import {m} in {name}")
    seen = set()
    todo = ["Audit"]
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(deps[n])
    if seen != set(paths):
        raise SystemExit(f"Unreferenced files: {sorted(set(paths) - seen)}")
    return paths, deps


def dependencies(mathlib):
    if mathlib:
        libs = [mathlib / ".lake/build/lib/lean"]
        libs.extend(sorted((mathlib / ".lake/packages").glob("*/.lake/build/lib/lean")))
        if not (libs[0] / "Mathlib").is_dir():
            raise SystemExit(f"Expected compiled Mathlib at {libs[0]}")
        return os.pathsep.join(map(str, libs))
    external = os.environ.get("LEAN_PATH", "")
    if not external:
        raise SystemExit("Run under lake env, or specify --mathlib DIR")
    return external


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="Mathlib v4.19.0 with its .lake cache")
    parser.add_argument("--jobs", type=int, default=2, help="concurrent Lean processes")
    parser.add_argument("--threads", type=int, default=1, help="threads per Lean process")
    parser.add_argument("--list", action="store_true", help="check the import closure and list sources only")
    parser.add_argument("--logs", type=Path, help="also save transcripts in a new directory")
    args = parser.parse_args()
    if args.jobs < 1 or args.threads < 1:
        parser.error("--jobs and --threads must be positive")
    logs = args.logs.resolve() if args.logs else None
    mathlib = args.mathlib.resolve() if args.mathlib else None
    os.chdir(ROOT)
    paths, deps = sources()
    if args.list:
        for name in sorted(paths):
            print(name)
        return
    version = subprocess.check_output(["lean", "--version"], encoding="utf-8").strip()
    if "version 4.19.0," not in version:
        raise SystemExit("Expected Lean 4.19.0. Found " + version)
    external = dependencies(mathlib)
    if logs:
        if logs.exists():
            parser.error("--logs requires a new directory to preserve previous runs")
        logs.mkdir(parents=True)
    order, warnings = [], []

    def report(line):
        print(line, flush=True)
        order.append(line + "\n")

    def save(name, output):
        if logs:
            (logs / name).write_bytes(output)

    report(version)
    report(f"Clean local build. {len(paths)} files. Jobs: {args.jobs}. Threads per process: {args.threads}.")
    with tempfile.TemporaryDirectory(prefix="sit-build-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + external, LEAN_NUM_THREADS=str(args.threads))
        lean = ["lean", "-j" + str(args.threads)]

        def invoke(cmd, src=None):
            p = subprocess.run(lean + cmd, env=env, input=src, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            output = p.stdout.replace(b"\r\n", b"\n")
            if p.returncode:
                sys.stderr.buffer.write(output)
                raise SystemExit("Lean failed on " + " ".join(cmd))
            return output

        def build(name):
            path = paths[name]
            obj = Path(tmp) / path.with_suffix(".olean")
            obj.parent.mkdir(exist_ok=True, parents=True)
            flags = [] if name == "Audit" else ["-o", str(obj)]
            return name, invoke(flags + [str(path)])

        # Schedule a module only after every project prerequisite has succeeded.
        waiting, done, pending = set(paths), set(), set()
        with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while waiting or pending:
                for n in sorted(waiting):
                    if deps[n] <= done:
                        pending.add(pool.submit(build, n))
                        waiting.remove(n)
                if not pending:
                    raise SystemExit("Local import cycle")
                finished, pending = cf.wait(pending, return_when=cf.FIRST_COMPLETED)
                for job in finished:
                    n, output = job.result()
                    if n == "Audit":
                        save("audit.txt", output)
                    elif output:
                        warnings.append(output)
                    if output:
                        sys.stdout.buffer.write(output)
                    done.add(n)
                    report(f"[{len(done)}/{len(paths)}] {n}")
        save("warnings.txt", b"".join(warnings))
        report(f"Module warnings: {sum(w.count(b'warning:') for w in warnings)}")
        for client, filename in [("All", "all.txt"), ("Index", "types.txt"), ("Locations", "locations.tsv")]:
            src = Path("verification", client + ".lean.txt").read_bytes()
            output = invoke(["--stdin"], src)
            save(filename, output)
            if client == "All":
                sys.stdout.buffer.write(output)
            report(f"{client} passed.")
        report("Source verification and audits passed.")
        save("build.txt", "".join(order).encode("utf-8"))


if __name__ == "__main__":
    main()
