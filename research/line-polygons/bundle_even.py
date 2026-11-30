"""Assemble the prospective even-order proof as one competition-format file."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

PROBLEM = "even-order-simple-polygon-line-maximum"
NAMESPACE = "OMA.S_even_order_simple_polygon_line_maximum"
MODULE = "OMAStatements.S_even_order_simple_polygon_line_maximum"


def assemble(source, output):
    visited = {"EvenOrderStatement", "Mathlib"}
    sections = []

    def visit(module):
        if module in visited:
            return
        visited.add(module)
        body = (source / (module + ".lean")).read_text(encoding="utf-8")
        for dependency in re.findall(r"^import ([\w.]+)$", body, flags=re.MULTILINE):
            visit(dependency)
        sections.append(re.sub(r"^import [\w.]+\n", "", body, flags=re.MULTILINE).strip())

    visit("EveryEven")
    result = "\n\n".join(
        ["import " + MODULE, *sections,
         "theorem OMA.solution : type_of% @" + NAMESPACE + ".main :=\n"
         "  EvenOrderGeometry.Normalized.every_even"]
    ) + "\n"
    output.write_text(result, encoding="utf-8")
    return len(sections), len(result.encode("utf-8"))


def verify(source, proof, project):
    """Compile the proposed statement and guarded single-file proof in isolation."""
    lake = os.environ.get("LAKE", "lake")
    dependency_path = subprocess.check_output(
        [lake, "env", "printenv", "LEAN_PATH"], cwd=project, text=True
    ).strip()
    lean = subprocess.check_output(
        [lake, "env", "which", "lean"], cwd=project, text=True
    ).strip()
    with TemporaryDirectory(prefix="polygon-submission-") as temporary:
        root = Path(temporary).resolve()
        statement = root / (MODULE.replace(".", "/") + ".lean")
        statement.parent.mkdir(parents=True)
        shutil.copyfile(source / "EvenOrderStatement.lean", statement)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(root), dependency_path]))
        args = [lean, "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                "--root=" + str(root)]
        subprocess.run([*args, "-o", str(statement.with_suffix(".olean")), str(statement)],
                       cwd=project, env=env, check=True, timeout=1800)
        guarded = root / "AuditedSubmission.lean"
        guarded.write_text(proof.read_text(encoding="utf-8")
                           + "\nexample : type_of% @_root_." + NAMESPACE
                           + ".main := _root_.OMA.solution\n#print axioms OMA.solution\n",
                           encoding="utf-8")
        run = subprocess.run([*args, str(guarded)], cwd=project, env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1800)
        print(run.stdout, end="")
        run.check_returncode()
        match = re.search(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", run.stdout, re.DOTALL)
        if not match:
            raise ValueError("The proof produced no axiom report")
        axioms = {name.strip() for name in match.group(1).split(",")}
        if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("Unexpected axioms: " + ", ".join(sorted(axioms)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--source", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--verify-in", type=Path, help="Pinned formal-conjectures Lake project")
    args = parser.parse_args()
    count, size = assemble(args.source, args.output)
    print(f"Assembled {count} modules in {size:,} bytes.")
    if args.verify_in:
        verify(args.source.resolve(), args.output.resolve(), args.verify_in.resolve())
