module

public import Hstar.QLessInduction
public import Hstar.ConvergenceRE

/-!
# Finite syntactic certificates for the oracle closure rule

Each finite subtable can be compiled into pure term syntax. The closure
rule can therefore be written with the primitive recursive convergence
certificate `Found` and membership in the given set of queries.
-/

@[expose] public noncomputable section

namespace Hstar.QLess

open Observation Observation.Behavior ClosedLambda
open PartrecCompiler (Found encodeTerm converges_iff_found)
open PlotkinFlat (eqC)
open Quoting (CODE quoteTerm denote_quoteTerm)

/-- Compile a single table entry using syntax for both quoted inputs. -/
def atomSyntax (p : Term × Term) : Term := Expr.closeFin
  ((cst rawSemi ⋆ (cst eqC ⋆ .const (quoteTerm p.1) ⋆ (cst CODE ⋆ v1)
    ⋆ (cst eqC ⋆ .const (quoteTerm p.2) ⋆ (cst CODE ⋆ v0) ⋆ .const .identity)) :
    Expr (Fin 2)).bindFin.bindFin)

theorem denote_atomSyntax (p : Term × Term) : (Algebra.denote (atomSyntax p) : Behavior) = atom p := by
  apply ext
  intro x
  apply ext
  intro y
  rw [atom_apply]
  simp only [atomSyntax, Expr.denote_closeFin, Expr.eval_bindFin_apply, Algebra.eval, eval_cst,
    denote_quoteTerm, Fin.cases_zero]
  rfl

/-- A finite list of entries yields a pure oracle term. -/
def oracleSyntax : List (Term × Term) → Term
  | [] => .bottom
  | p :: ps => .join (atomSyntax p) (oracleSyntax ps)

theorem denote_oracleSyntax (ps : List (Term × Term)) :
    (Algebra.denote (oracleSyntax ps) : Behavior) = oracle ps.toFinset := by
  classical
  induction ps with
  | nil => exact denote_bottom
  | cons p ps ih =>
      change app (app (Algebra.denote .j) (Algebra.denote (atomSyntax p)))
        (Algebra.denote (oracleSyntax ps)) = _
      rw [j_apply, denote_atomSyntax, ih, List.toFinset_cons]
      change atom p ⊔ ps.toFinset.sup atom = (insert p ps.toFinset).sup atom
      exact Finset.sup_insert.symm

private theorem trace_denote_foldl (args : List Term) (t : Term) :
    args.map Code.ofTerm ∈ (Algebra.denote t : Behavior).traces ↔
      Converges (.ofTerm (args.foldl Term.app t)) := by
  rw [denote_eq, mem_traces_ofCode, ← converges_applyArgs]
  have h (t : Term) : (Code.ofTerm t).applyArgs (args.map Code.ofTerm) =
      .ofTerm (args.foldl Term.app t) := by
    induction args generalizing t with
    | nil => rfl
    | cons c cs ih => exact ih (.app t c)
  rw [h]

private theorem trace_replace_args (b : Behavior) (args : List Code) :
    (args.map fun c => Code.ofTerm (termOf (ofCode c))) ∈ b.traces ↔ args ∈ b.traces := by
  induction args generalizing b with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.map_cons, ← mem_traces_app, ← denote_eq, denote_termOf, ih]

/-- The one-round rule in terms of finite lists and convergence witnesses. -/
theorem follows_iff_found (R : Table) (a m : Term) : Follows R (a, m) ↔
    ∀ args : List Term, (∃ k, Found (encodeTerm (args.foldl Term.app a)) k) →
      ∃ ps : List (Term × Term), (∀ p ∈ ps, p ∈ R) ∧
        ∃ k, Found (encodeTerm (args.foldl Term.app (.app m (oracleSyntax ps)))) k := by
  classical
  constructor
  · intro h args ha
    obtain ⟨F, hF, htrace⟩ := h (args.map Code.ofTerm)
      ((trace_denote_foldl args a).mpr ((converges_iff_found _).mpr ha))
    refine ⟨F.toList, fun p hp => hF (Finset.mem_toList.mp hp), ?_⟩
    apply (converges_iff_found _).mp
    apply (trace_denote_foldl args _).mp
    change args.map Code.ofTerm ∈ (app (Algebra.denote m) (Algebra.denote (oracleSyntax F.toList))).traces
    rw [denote_oracleSyntax, Finset.toList_toFinset]
    exact htrace
  · intro h args ha
    let terms := args.map fun c => termOf (ofCode c)
    have hh (b : Behavior) : terms.map Code.ofTerm ∈ b.traces ↔ args ∈ b.traces := by
      simpa only [terms, List.map_map, Function.comp_def] using trace_replace_args b args
    obtain ⟨ps, hps, hk⟩ := h terms
      ((converges_iff_found _).mp ((trace_denote_foldl terms a).mp ((hh _).mpr ha)))
    refine ⟨ps.toFinset, fun p hp => hps p (List.mem_toFinset.mp hp), (hh _).mp ?_⟩
    have ht := (trace_denote_foldl terms _).mpr ((converges_iff_found _).mpr hk)
    change terms.map Code.ofTerm ∈ (app (Algebra.denote m) (Algebra.denote (oracleSyntax ps))).traces at ht
    rwa [denote_oracleSyntax] at ht

end Hstar.QLess
