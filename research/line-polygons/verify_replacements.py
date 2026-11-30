"""Build and audit the verified components of the polygon construction.

Run from the pinned formal-conjectures Lake project, or pass its directory
as the first argument. The all-orders induction is in the written proof.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

# Declaration names are fixed, so a missing audit entry is also a failure.
MODULES = {
    "EvenOrderStatement": (),
    "ArrangementGeometry": (
        "EvenOrderGeometry.upper_even", "EvenOrderGeometry.maximum_at_four",
        "EvenOrderGeometry.Trace.drawing", "EvenOrderGeometry.Trace.clearCorners_of_consecutive",
        "EvenOrderGeometry.even_induction",
    ),
    "ReplacementChecks": tuple("LineReplacement." + name for name in (
        "base_valid", "three_valid", "five_valid", "base_pivot", "five_pivot",
        "crossing_limit", "simultaneous_order", "strand_order", "all_strand_endpoints",
        "next_strand_bank", "last_exit", "pairs_append_even", "splice_from_left",
        "splice_from_right", "splice_occupied_passage", "walkAt_bijective", "walkAt_step",
        "connected_substitution", "transverse_expansion", "transverse_order",
        "warp_injective", "warp_limit", "warp_height", "warp_preserves_opposite", "bundle_connected",
    )),
    "NineLineChecks": tuple("OddLineReplacement." + name for name in (
        "same_verified", "opposite_verified", "seed3_verified", "seed5_verified",
        "seed7_verified", "seed9_verified",
    )),
    "RetainedCrossings": tuple("LineReplacement." + name for name in (
        "retained_card", "adjacentIndex_ne", "adjacentIndex_involutive", "ordered_interval_endpoints",
    )),
    "RowOrders": tuple("LineReplacement.RowOrders." + name for name in (
        "Expansion.ordered", "value_transversal", "crossing_of_new_lines",
        "rational_scale", "crossingCoord_eq", "realize_rows",
    )),
    "PairedArrangement": (
        "EvenOrderGeometry.cycle_enumeration", "EvenOrderGeometry.PairedArrangement.realize",
    ),
    "CrossingIntervals": (
        "EvenOrderGeometry.CrossingIntervals.realize", "EvenOrderGeometry.SortedRows.intervals",
        "EvenOrderGeometry.SortedRows.clear", "EvenOrderGeometry.SortedRows.polygon",
    ),
    "MatchingMaximum": (
        "EvenOrderGeometry.MatchedConfiguration.maximum", "EvenOrderGeometry.maximum_from_sorted_rows",
    ),
}


def verify(project):
    source = Path(__file__).resolve().parent
    args = [os.environ.get("LAKE", "lake"), "env", "lean",
            "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    with TemporaryDirectory(prefix="polygon-proof-") as temporary:
        build = Path(temporary).resolve()
        search = os.pathsep.join(filter(None, [str(build), os.environ.get("LEAN_PATH")]))
        env = dict(os.environ, LEAN_PATH=search)
        for module in MODULES:
            print("Building", module, flush=True)
            subprocess.run([*args, "--root=" + str(source), "-o", str(build / (module + ".olean")),
                            str(source / (module + ".lean"))], cwd=project, env=env, check=True)
        declarations = [decl for group in MODULES.values() for decl in group]
        audit = build / "Audit.lean"
        audit.write_text("".join("import " + module + "\n" for module in MODULES)
                         + "".join("#print axioms " + decl + "\n" for decl in declarations))
        run = subprocess.run([*args, str(audit)], cwd=project, env=env, check=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        for decl in declarations:
            result = re.search("'" + re.escape(decl) + r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                               run.stdout, re.DOTALL)
            if not result:
                raise ValueError("missing axiom report for " + decl)
            axioms = set(filter(None, (item.strip() for item in (result[1] or "").split(","))))
            extra = axioms - {"propext", "Classical.choice", "Quot.sound"}
            if extra:
                raise ValueError(f"{decl} depends on {sorted(extra)}")
        print(f"Kernel audit passed for {len(declarations)} declarations.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, nargs="?", default=Path.cwd())
    verify(parser.parse_args().project.resolve())
