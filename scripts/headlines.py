#!/usr/bin/env python3
"""Regenerate Test/Headlines.lean, which pins the statements and axioms of
the headline theorems with #guard_msgs. Edit SECTIONS to add theorems; after
an intended statement change, rerun this script and review the diff.

Usage: python3 scripts/headlines.py
"""

import json
import pathlib
import subprocess

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "Test" / "Headlines.lean"

SECTIONS = [
    ("ABIND box pairs", [
        "Hstar.Observation.Behavior.boxPair_exact",
        "Hstar.Observation.Behavior.aBind_boxPairCallback",
        "Hstar.Observation.Completion.boxPairs_lt_A",
    ]),
    ("Generic ABIND head rules", [
        "Hstar.GenericABind.code_converges_iff",
        "Hstar.GenericABind.code_order_reflects",
        "Hstar.GenericABind.local_context_lemma_false",
        "Hstar.GenericABind.lambda_mismatch_contextual_rewrite_unsound",
        "Hstar.GenericABind.single_binder_adequacy",
        "Hstar.GenericABind.closed_adequacy_of_extended_comparisons",
        "Hstar.ABindFieldBoxes.retraction_exact",
        "Hstar.ABindFieldBoxes.forgedFieldCallback_top",
        "Hstar.GenericABind.callback_exact_approximation",
        "Hstar.GenericABind.approximation",
        "Hstar.GenericABind.BadForward.exact_discriminator",
        "Hstar.GenericABind.closed_adequacy_sound",
        "Hstar.GenericABind.retract_section_head",
        "Hstar.GenericABind.retract_join_head",
        "Hstar.GenericABind.fresh_section_test_iff",
        "Hstar.GenericABind.BadForward.not_less_var",
        "Hstar.GenericABind.semiTest_converges_iff",
        "Hstar.GenericABind.BadForward.concrete_semi_top",
        "Hstar.GenericABind.dominance_of_balanced_retraction",
        "Hstar.GenericABind.discharge_unused_retraction_head",
        "Hstar.GenericABind.discharge_unused_section_head",
        "Hstar.GenericABind.discharge_unused_both_head",
        "Hstar.GenericABind.callback_div_top_bound",
        "Hstar.GenericABind.compose_binder_probe_iff",
        "Hstar.GenericABind.converges_rebase_iff",
        "Hstar.GenericABind.SKJA.converges_finite_choice",
        "Hstar.GenericABind.pair_choice_head_cost",
        "Hstar.GenericABind.Expr.denoteWith_bind_choices",
        "Hstar.GenericABind.Expr.denote_finite_choice",
        "Hstar.GenericABind.closed_adequacy_of_assigned_dominance",
        "Hstar.GenericABind.code_order_preserves_of_assigned_dominance",
        "Hstar.GenericABind.closed_context_lemma_of_assigned_dominance",
        "Hstar.GenericABind.forwarding_context_iff_of_assigned_dominance",
        "Hstar.GenericABind.contextual_discharge_both_of_assigned_dominance",
        "Hstar.GenericABind.contextual_discharge_retraction_of_assigned_dominance",
        "Hstar.GenericABind.contextual_discharge_section_of_assigned_dominance",
        "Hstar.Observation.admissible_payload_cover_cost",
        "Hstar.GenericABind.dominance_of_payload_coverage",
        "Hstar.GenericABind.closed_adequacy_of_dynamic_retraction",
        "Hstar.GenericABind.closed_adequacy_of_dynamic_payload_coverage",
        "Hstar.GenericABind.DynamicPayloadCover.empty_of_no_head",
        "Hstar.GenericABind.DynamicPayloadCover.constructor_call",
        "Hstar.GenericABind.DynamicPayloadCover.retraction",
        "Hstar.GenericABind.HeadExposure.eta_replay",
        "Hstar.GenericABind.retraction_free_forwarding_cost",
        "Hstar.GenericABind.retraction_free_forwarding_iff",
        "Hstar.GenericABind.retraction_free_section_cost",
        "Hstar.Observation.admissible_section_profile_cost",
        "Hstar.GenericABind.dynamic_balanced_retraction",
        "Hstar.GenericABind.dominance",
        "Hstar.GenericABind.callback_adequacy",
        "Hstar.GenericABind.closed_adequacy",
        "Hstar.Observation.Behavior.retraction_balanced_upper",
        "Hstar.Observation.Behavior.retraction_join_trace_bound",
        "Hstar.Observation.Behavior.retraction_trace_separation",
    ]),
    ("Search additivity premises", [
        "Hstar.LambdaKappa.preservesJoin_of_additive",
        "Hstar.LambdaKappa.denote_sup_of_additiveIn",
        "Hstar.LambdaKappa.fill_sup_of_additiveIn",
        "Hstar.JoinContext.variable_map_sup",
        "Hstar.BindingExpr.check_sound",
        "Hstar.BindingExpr.denote_sup_of_additiveInΓ",
        "Hstar.BindingExpr.typed_eta_checked",
        "Hstar.BindingExpr.checked_result_preservesJoin",
        "Hstar.BindingExpr.checked_variable_argument_sup",
        "Hstar.BindingExpr.check_bind",
        "Hstar.BindingExpr.copiedSelector_contract",
        "Hstar.additive_binding_needs_result_contract",
        "Hstar.LambdaKappa.Occurrence.prune_join",
        "Hstar.LambdaKappa.Occurrence.compile_prune_finite",
        "Hstar.LambdaKappa.Occurrence.choose_pruning",
        "Hstar.TypedOccurrence.pathTest_sound",
        "Hstar.TypedOccurrence.compile_prune_finite",
        "Hstar.BindingExpr.selector_checked",
        "Hstar.BindingExpr.selector_applyList",
        "Hstar.BindingExpr.selector_checked_over",
        "Hstar.ObserverExpr.check_sound",
        "Hstar.ObserverExpr.choose_observes",
        "Hstar.SearchSudoku.peerCase_checked",
        "Hstar.SearchSudoku.differentHead_checked",
        "Hstar.SearchSudoku.different_digits",
        "Hstar.SearchSudoku.chooser_observes",
        "Hstar.SearchSudoku.chooser_denote",
        "Hstar.SearchSudoku.digitTerm_applyList",
        "Hstar.SearchSudoku.chooseTerm_apply",
        "Hstar.SearchSudoku.Schedule.path_checked",
        "Hstar.SearchSudoku.Schedule.compile_prune_finite",
        "Hstar.SearchSudoku.threeCells_path_checked",
        "Hstar.Observation.HeadExpr.eval_top_eq_sup_killed",
        "Hstar.Observation.Behavior.universallyAdditive_of_le",
        "Hstar.Observation.Behavior.universallyAdditive_iff",
        "Hstar.Observation.Behavior.not_universallyAdditive_iff",
        "Hstar.Observation.Behavior.topBotPair_universallyAdditive",
        "Hstar.Observation.Behavior.topBotPair_botTopPair_incomparable",
        "Hstar.Observation.Behavior.identity_pair_additivity_counterexample",
        "Hstar.Observation.Behavior.pair_universallyAdditive_iff",
        "Hstar.Observation.Behavior.pair_no_collapse_iff_mixed_test",
    ]),
    ("Operational A task audit", [
        "Hstar.Polynomial.valid_two_handlers_at_one_handler",
        "Hstar.PomagmaRules.boox_comp_boool",
        "Hstar.PomagmaRules.boox_comp_suum",
        "Hstar.PomagmaRules.boox_comp_maaybe",
        "Hstar.PomagmaRules.boool_comp_boox",
        "Hstar.PomagmaRules.suum_comp_boox",
        "Hstar.PomagmaRules.maaybe_comp_boox",
        "Hstar.PomagmaRules.prood_comp_boool",
        "Hstar.PomagmaRules.prood_comp_suum",
        "Hstar.PomagmaRules.prood_comp_maaybe",
        "Hstar.PomagmaRules.semi_comp_boool",
        "Hstar.PomagmaRules.boool_comp_semi",
        "Hstar.PomagmaRules.maaybe_comp_semi",
        "Hstar.PomagmaRules.semi_comp_maaybe",
        "Hstar.PomagmaRules.boool_comp_prood",
        "Hstar.PomagmaRules.maaybe_comp_prood",
        "Hstar.PomagmaRules.suum_comp_prood",
        "Hstar.Polynomial.Cast.erasure_obligation_le",
        "Hstar.Polynomial.Cast.sup_erasure_obligation",
        "Hstar.Polynomial.Cast.repairTerm_of_valid",
        "Hstar.Polynomial.Cast.repairTerm_spec",
        "Hstar.TypeConstruction.IsClosure.comp_isClosure_iff_preserves_fixed",
        "Hstar.JoinContext.eval_sup",
        "Hstar.JoinContext.aBind_comm",
        "Hstar.AFusionSyntax.check_iff",
        "Hstar.AFusionSyntax.BetaStep.preserves_fused",
        "Hstar.AFusionSyntax.BetaStep.denote_eq",
        "Hstar.AFusionSyntax.Fused.aBind_fusion",
        "Hstar.Observation.Behavior.aBind_comm",
        "Hstar.Observation.Behavior.coherent_rejection_counterexample",
        "Hstar.AIndexedRewriting.terminating",
        "Hstar.AIndexedRewriting.confluent",
        "Hstar.AIndexedRewriting.normalize_normal",
        "Hstar.Polynomial.denote_payloadMapTerm",
        "Hstar.Polynomial.Cast.payloadMap_comm",
        "Hstar.Polynomial.Cast.payloadMap_comp_isClosure",
        "Hstar.TypeConstruction.ScottNumeral.cast_unfold",
        "Hstar.TypeConstruction.ScottNumeral.cast_isClosure",
        "Hstar.Observation.Behavior.raw_recursion_inside_closure_counterexample",
    ]),
    ("Pomagma reflection and cast rules", [
        "Hstar.Polynomial.Cast.head_round_eq",
        "Hstar.Observation.Behavior.nuumCast_inr_eq",
        "Hstar.PomagmaRules.suum_i",
        "Hstar.PomagmaRules.nuum_inr",
        "Hstar.PomagmaRules.maaybe_i",
        "Hstar.PomagmaRules.nuum_i",
        "Hstar.PomagmaRules.nuum_inr_i",
        "Hstar.PomagmaRules.suum_not_le_semi",
        "Hstar.PomagmaRules.suum_not_le_unit",
        "Hstar.PomagmaRules.nuum_not_le_maaybe",
        "Hstar.PomagmaRules.nuum_not_le_maybe",
        "Hstar.PomagmaRules.top_le_of_top_le_app_bot",
        "Hstar.PomagmaRules.le_bot_of_app_top_le_bot",
        "Hstar.PomagmaRules.top_le_of_top_le_comp",
        "Hstar.PomagmaRules.le_bot_of_comp_le_bot",
        "Hstar.PomagmaRules.top_le_of_top_le_subs",
        "Hstar.PomagmaRules.le_bot_of_subs_le_bot",
        "Hstar.PomagmaRules.top_le_of_top_le_tran_bot",
        "Hstar.PomagmaRules.le_bot_of_tran_top_le_bot",
        "Hstar.PomagmaRules.top_le_of_top_le_w",
        "Hstar.PomagmaRules.le_bot_of_w_le_bot",
        "Hstar.PomagmaRules.div_aBind",
        "Hstar.PomagmaRules.semi_aBind",
        "Hstar.PomagmaRules.boool_aBind",
        "Hstar.PomagmaRules.boox_aBind",
        "Hstar.PomagmaRules.maaybe_aBind",
        "Hstar.PomagmaRules.suum_aBind",
        "Hstar.PomagmaRules.prood_aBind",
        "Hstar.PomagmaRules.boool_erasure",
        "Hstar.PomagmaRules.boox_erasure",
        "Hstar.PomagmaRules.maaybe_erasure",
        "Hstar.PomagmaRules.suum_erasure",
        "Hstar.PomagmaRules.prood_erasure",
        "Hstar.PomagmaRules.maaybe_envelope_or_top",
        "Hstar.PomagmaRules.suum_envelope_or_top",
        "Hstar.PomagmaRules.prood_envelope_or_top",
        "Hstar.PomagmaRules.maaybe_bot",
        "Hstar.PomagmaRules.maaybe_ci",
        "Hstar.PomagmaRules.prood_a",
        "Hstar.PomagmaRules.div_comp_semi",
        "Hstar.PomagmaRules.div_comp_boool",
        "Hstar.PomagmaRules.div_comp_bool",
        "Hstar.PomagmaRules.div_comp_boox",
        "Hstar.PomagmaRules.div_comp_maaybe",
        "Hstar.PomagmaRules.div_comp_maybe",
        "Hstar.PomagmaRules.div_comp_suum",
        "Hstar.PomagmaRules.div_comp_sum",
        "Hstar.PomagmaRules.div_comp_prood",
        "Hstar.PomagmaRules.div_comp_nuum",
        "Hstar.PomagmaRules.div_comp_num",
        "Hstar.PomagmaRules.semi_comp_boox",
        "Hstar.PomagmaRules.boox_comp_semi",
        "Hstar.PomagmaRules.semi_comp_prood",
        "Hstar.PomagmaRules.prood_comp_semi",
        "Hstar.PomagmaRules.boox_comp_prood",
        "Hstar.PomagmaRules.prood_comp_boox",
        "Hstar.PomagmaRules.boool_comp_suum",
        "Hstar.PomagmaRules.suum_comp_boool",
        "Hstar.PomagmaRules.boool_comp_maaybe_comm",
        "Hstar.PomagmaRules.suum_comp_maaybe_comm",
        "Hstar.PomagmaRules.boool_meet_maaybe",
        "Hstar.PomagmaRules.suum_meet_maaybe",
    ]),
    ("Sound A reduction and closure composition", [
        "Hstar.Observation.Behavior.aBind_preservesJoin_comm",
        "Hstar.Observation.Behavior.aBind_polynomial_comm",
        "Hstar.Observation.Behavior.aBind_cast_comm",
        "Hstar.Observation.Behavior.rawProod_aConstructor",
        "Hstar.Observation.Behavior.aBind_duplicate_strict",
        "Hstar.AUpperRewriting.upper_rewriting_not_confluent",
        "Hstar.TypeConstruction.IsClosure.range_eq_divergenceBiorthogonal_iff",
        "Hstar.Observation.Behavior.aBind_accept",
        "Hstar.Observation.Behavior.reductionSeedProbes_incomplete",
        "Hstar.TypeConstruction.IsClosure.dependentArrow",
        "Hstar.TypeConstruction.ClosureChurch.nonnumeral_inhabitant",
        "Hstar.Polynomial.Cast.constructor_dichotomy",
        "Hstar.Polynomial.raw_comp_eq_intersection",
        "Hstar.Polynomial.Partial.raw_comp_eq_meet",
        "Hstar.Polynomial.Partial.raw_absent_eq_div",
        "Hstar.Polynomial.different_handler_counts_not_div",
        "Hstar.TypeConstruction.IsClosure.range_subset_iff",
        "Hstar.TypeConstruction.arrow_comp",
        "Hstar.TypeConstruction.IsClosure.comp_isClosure_iff",
    ]),
    ("Convergence conjunction on classes containing divergence", [
        "Hstar.Observation.Behavior.exists_splits_iff",
        "Hstar.Observation.Behavior.exists_splitsMany_iff",
        "Hstar.Observation.Behavior.killed_iff_le_killableUpper",
        "Hstar.Observation.Behavior.uniformlyKillable_iff_exists_upper",
        "Hstar.Observation.Behavior.killable_not_identity_extractable",
    ]),
    ("The three characterizations of A", [
        "Hstar.Observation.Completion.A_eq_sSup_terms",
        "Hstar.Observation.Behavior.eq_aConstructor_of_aTheory",
        "Hstar.Observation.Behavior.embed_eq_A_of_aTheory",
        "Hstar.Observation.Behavior.aSpec_aConstructor",
        "Hstar.Observation.Behavior.a_tfae",
        "Hstar.Observation.Behavior.aConstructor_app_sup",
        "Hstar.Term.aConstructor_def",
        "Hstar.Observation.Completion.aConstructor_eq_A",
        "Hstar.Observation.Completion.a_definable",
    ]),
    ("Named A-generated types are closures", [
        "Hstar.Observation.Behavior.aConstructor_k",
        "Hstar.Observation.Behavior.closure_div",
        "Hstar.Observation.Behavior.rawSemi_eq_semiCandidate",
        "Hstar.Observation.Behavior.closure_semiCandidate",
        "Hstar.Observation.Behavior.closure_rawBoool",
        "Hstar.Observation.Behavior.rawBoool_preservesJoin",
        "Hstar.Observation.Behavior.closure_rawBoox",
        "Hstar.Observation.Behavior.rawBoox_preservesJoin",
        "Hstar.Observation.Behavior.closure_rawMaaybe",
        "Hstar.Observation.Behavior.closure_rawSuum",
        "Hstar.Observation.Behavior.closure_rawProod",
        "Hstar.Observation.Behavior.boxCast_fixed_iff",
    ]),
    ("Every finite Church polynomial signature", [
        "Hstar.Polynomial.raw_closure",
        "Hstar.Polynomial.raw_preservesJoin",
        "Hstar.Polynomial.Cast.erase_raw",
        "Hstar.Polynomial.erase_reflect_bot",
        "Hstar.Polynomial.Cast.erase_trichotomy",
        "Hstar.Observation.Behavior.maaybeErase_rawMaaybe",
        "Hstar.Observation.Behavior.suumErase_rawSuum",
        "Hstar.Observation.Behavior.proodErase_rawProod",
        "Hstar.Observation.Behavior.booxErase_rawBoox",
        "Hstar.Observation.Behavior.booolErase_rawBoool",
    ]),
    ("Definable Data Types as Lattices", [
        "Hstar.Observation.bohm_out_of_readback",
        "Hstar.Observation.pure_range_singleton_or_infinite",
        "Hstar.Polynomial.raw_fixed_context_density",
        "Hstar.Polynomial.raw_nullary_fixed_iff",
        "Hstar.Polynomial.nullaryInhabitants_card",
        "Hstar.Polynomial.denote_exactTerm",
        "Hstar.Polynomial.exact_fixed_iff",
        "Hstar.Polynomial.exact_fixed_bot_iff",
        "Hstar.ChurchNumeral.atom_raw_eq_div",
        "Hstar.ChurchNumeral.endo_raw_eq_semi",
        "Hstar.ChurchNumeral.raw_eq_top_iff",
        "Hstar.ChurchNumeral.raw_botIterator_cases",
        "Hstar.ChurchNumeral.raw_fixes_of_top_or_treeCover",
        "Hstar.ChurchNumeral.treeOutputCover_iff_finite",
        "Hstar.ChurchNumeral.church_closure_and_data_iff_outputCover",
        "Hstar.ChurchNumeral.ApplicativeRound.raw_eq",
        "Hstar.ChurchNumeral.arity_only_misses_nonForwarding",
        "Hstar.ChurchNumeral.internalJoin_counterexample",
        "Hstar.Observation.Behavior.rawSemi_cases",
        "Hstar.Observation.Behavior.div_rejects_nonstrict",
        "Hstar.Observation.Behavior.aBind_comp",
        "Hstar.Observation.Behavior.aBind_sup",
        "Hstar.Observation.Behavior.boolNegation_k",
        "Hstar.Observation.Behavior.boolNegation_false",
        "Hstar.Observation.Behavior.boolNegation_join",
        "Hstar.Observation.Behavior.boolNegation_comp",
        "Hstar.Observation.Behavior.booolNegation_join",
        "Hstar.TypeConstruction.IsClosure.dependentArrow",
        "Hstar.TypeConstruction.isClosure_forall_closures",
    ]),
    ("Hereditary closure and Church data correctness", [
        "Hstar.Hereditary.raw_fixes_typed",
        "Hstar.Hereditary.raw_closure_of_outputCover",
        "Hstar.Hereditary.Forwarding.cancel",
        "Hstar.Hereditary.Forwarding.observe_failed_eta",
        "Hstar.Hereditary.raw_finite_eq_probe",
        "Hstar.Hereditary.raw_finite_idempotent",
        "Hstar.Hereditary.closure_raw",
        "Hstar.ChurchNumeral.raw_finiteTree",
        "Hstar.ChurchNumeral.treeOutputCover",
        "Hstar.ChurchNumeral.typedOutputCover",
        "Hstar.ChurchNumeral.raw_fixed_iff_top_or_finite_joins",
    ]),
]

HEADER = """module

import Hstar

/-! # Headline theorems

Generated by `python3 scripts/headlines.py`. Each `#guard_msgs` pins a
headline theorem's exact statement and axioms, so `lake test` fails if a
statement changes or a new axiom appears. This file is also a compact,
checked index of the main results; see the README for their meaning.
-/
"""


def commands():
    for title, names in SECTIONS:
        yield f"\n/-! ## {title} -/\n"
        for name in names:
            yield f"#check @{name}"
            yield f"#print axioms {name}"


def main():
    plain = [c for c in commands()]
    OUT.write_text(HEADER + "\n".join(plain) + "\n")
    result = subprocess.run(["lake", "env", "lean", "--json", str(OUT)], cwd=ROOT,
                            capture_output=True, text=True)
    by_line = {}
    for line in result.stdout.splitlines():
        msg = json.loads(line)
        if msg["severity"] != "information":
            raise SystemExit(f"{msg['severity']}: {msg['data']}")
        by_line.setdefault(msg["pos"]["line"], []).append(msg["data"].rstrip("\n"))
    header_lines = HEADER.count("\n")
    out, lineno = [], header_lines
    for cmd in plain:
        lineno += 1
        if cmd.startswith("#"):
            msgs = by_line.get(lineno, [])
            assert len(msgs) == 1, (cmd, msgs)
            out.append(f"/--\ninfo: {msgs[0]}\n-/\n#guard_msgs in\n{cmd}")
        else:
            out.append(cmd)
        lineno += cmd.count("\n")
    OUT.write_text(HEADER + "\n".join(out) + "\n")
    print(f"wrote {OUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
