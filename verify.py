"""Run with lake env python verify.py after fetching the pinned Mathlib build."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor

def run(*cmd):
    result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = result.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n")
    if result.returncode:
        raise RuntimeError(f"{cmd} exited {result.returncode}\n{out}")
    return out

def emit(s):
    print(s, flush=True)

def source_files():
    return sorted(Path("Splitting").glob("*.lean")) + [Path("Splitting.lean")]

def main():
    if "LEAN_PATH" not in os.environ:
        raise RuntimeError("Use lake env python verify.py")
    emit(run("lean", "--version").strip())
    emit("Toolchain " + Path("lean-toolchain").read_text().strip())
    code = {str(f.with_suffix("")).replace(os.sep, "."): f for f in source_files()}
    names = []
    for f in [*code.values(), Path("Replay.lean"), Path("verify.py"), Path("lakefile.toml"),
              Path("lake-manifest.json"), Path("lean-toolchain")]:
        src = f.read_text(encoding="utf-8")
        emit(f"SHA256 (LF) {hashlib.sha256(src.encode()).hexdigest()}  {f.as_posix()}")
        if f in code.values():
            if re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|extern|implemented_by|"
                         r"run_tac|run_cmd|elab|macro|sorryAx|ofReduceBool|ofReduceNat)\b", src):
                raise RuntimeError(f"unexpected token in {f}")
            names.extend(re.findall(r"(?m)^theorem (\w+)", src))
    emit(f"Proof source scan PASS. {len(names)} public theorems.")
    root = Path(".lake/build/lib/lean").resolve()
    external = [p for p in os.environ["LEAN_PATH"].split(os.pathsep) if p and Path(p).resolve() != root]
    with tempfile.TemporaryDirectory(dir=".lake") as dest:
        os.environ["LEAN_PATH"] = os.pathsep.join([str(Path(dest).resolve()), *external])
        p = Path(dest)
        (p / "Splitting").mkdir()
        def check(mod):
            f = code[mod]
            out = run("lean", "-j2", "-DwarningAsError=true", "-o", str(p / f.with_suffix(".olean")), str(f))
            if out.strip():
                emit(out)
            emit(f"PASS lean {mod}")
        deps = {m: set(re.findall(r"(?m)^import (Splitting\.\w+)", f.read_text(encoding="utf-8")))
                for m, f in code.items()}
        done = set()
        with ThreadPoolExecutor(max_workers=2) as pool:
            while len(done) < len(deps):
                ready = sorted(m for m in deps if m not in done and deps[m] <= done)
                if not ready:
                    raise RuntimeError("Unresolved imports")
                list(pool.map(check, ready))
                done.update(ready)
        audit = p / "Audit.lean"
        audit.write_text("import Splitting\n" + "".join(
            f"#check Splitting.{n}\n#print axioms Splitting.{n}\n" for n in names), encoding="utf-8")
        report = run("lean", "-DwarningAsError=true", str(audit))
        emit(report)
        if len(re.findall(r"(?:depends on axioms:|does not depend on any axioms)", report)) != len(names):
            raise RuntimeError("incomplete public audit")
        replay = run("lean", "-DwarningAsError=true", "--run", "Replay.lean")
        emit(replay)
        for m in code:
            if m + "  " not in replay:
                raise RuntimeError(f"Missing module in replay: {m}")
        emit("PASS clean source check, theorem statements, axiom audit and fresh replay")

if __name__ == "__main__":
    main()
