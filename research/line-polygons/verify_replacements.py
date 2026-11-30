"""Build and audit the verified components of the polygon construction.

Run from the pinned formal-conjectures Lake project, or pass its directory
as the first argument. The audit includes the complete even-order induction.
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
    "GeneralPosition": tuple("EvenOrderGeometry.GeneralPosition." + name for name in (
        "sortedRows", "sorted_enumeration", "pos_injective",
        "row_bijective",
    )),
    "CrossingRanks": tuple("EvenOrderGeometry." + name for name in (
        "beforeCount_odd_of_covered", "SortedRows.odd_of_covered", "GeneralPosition.rank_rows",
        "GeneralPosition.safe_of_matching_ranks", "GeneralPosition.along_of_selected", "GeneralPosition.maximum_of_ranks",
    )),
    "NormalizedLines": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "exactLines", "configuration", "crossing_replacement",
        "shear_order",
    )),
    "AffineReplacement": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "Valid.noTriple", "Valid.shear", "near_pair",
        "far_pair", "eventually_valid",
    )),
    "RankReplacement": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "rank_remote", "remote_parity", "transverse_remote",
        "cluster_rank", "transverse_cluster",
    )),
    "PivotContinuations": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "rank_scale_parity", "continuation_sign", "thin_direction",
        "preserves_opposite",
    )),
    "LiftingSides": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "rank_on_copy", "copied_side", "bank_ranks",
        "connector", "bundle_by_ranks", "actual_bundle_connected",
    )),
    "RepeatablePlacement": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "base_general_position", "three_general_position", "five_general_position",
        "three_increasing", "five_increasing", "recentered_valid",
        "choose_replacement",
    )),
    "ExteriorAttachments": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "old_port_attaches", "unchanged_edge", "actual_remote_count",
    )),
    "VerticalPassage": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "gap_separates_sides", "vertical_rank", "vertical_passage",
    )),
    "OrientedCrossings": tuple("EvenOrderGeometry.LineMatching." + name for name in (
        "toCorner_surjective", "geometric_rank", "maximum",
    )),
    "MatchingSums": tuple("EvenOrderGeometry.LineMatching." + name for name in (
        "left_rank", "right_rank", "remaining",
    )),
    "ReplacementRows": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "oldCoord_eq", "newCoord_eq", "old_pivot_ranks",
        "remote_rank_parity", "central_rank",
    )),
    "OmissionSafety": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "old_separation", "replacement_safe",
    )),
    "RationalModels": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "rationalRank_real", "model_rank", "model_connected",
        "model_safe",
    )),
    "CentralModels": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "three_model", "five_model", "three_coefficients",
        "five_coefficients",
    )),
    "CentralPassage": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "central_path", "five_pivot_offset", "preserves_pivot_gap",
    )),
    "TransverseRows": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "away_remote", "old_transverse", "full_transverse",
        "full_bank", "full_copy",
    )),
    "LiftedReachability": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "join_on_other", "full_bundle_connected",
    )),
    "PairedPorts": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "paired_port", "vertical_ports",
    )),
    "AssemblePaths": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "every_crossing_covered", "assemble_cycle",
    )),
    "VerticalAttachments": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "vertical_remote", "vertical_intact", "splice_vertical",
    )),
    "TransverseAttachments": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "far_edges", "port_edges",
    )),
    "ModelEnds": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "retained_count", "Center.evenLocal", "threeCenter",
        "fiveCenter",
    )),
    "FrameConnectivity": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "Frame.omission_test", "Frame.connected_copies", "Frame.center_covered",
        "Frame.transverse_paths", "Frame.vertical_path", "Frame.paired_path",
        "Frame.connected",
    )),
    "ExactStep": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "normalized_max", "Frame.exact", "Frame.enlarged_exact",
    )),
    "FourLineFrame": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "base_walk", "fourFrame", "maximum_at_six",
        "maximum_at_eight",
    )),
    "RelabelRanks": tuple("EvenOrderGeometry.LineMatching." + name for name in (
        "relabelRank", "relabelSafe", "relabelMove",
        "relabelConnected",
    )),
    "RecenterFrame": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "next_mates", "next_valid", "next_order",
        "next_rank",
    )),
    "MarkedRanks": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "marked_remote", "marked_local", "old_local_unpaired",
        "recover_old_side", "next_marked_rank", "next_transverse_rank",
    )),
    "InvariantStep": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "local_continuations", "remote_continuations", "all_continuations",
        "next_cut_parities", "Frame.next_frame",
    )),
    "EveryEven": tuple("EvenOrderGeometry.Normalized." + name for name in (
        "every_even",
    )),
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
