module

public import Hstar.Oracle.FirstOrder
import Hstar.Archive.PlotkinRE
import Hstar.ConvergenceRE
import Hstar.Oracle.QLessTrees
import Hstar.Pair.JoinObstruction

/-! # A direct universal-existential query using pure enumeration -/

@[expose] public noncomputable section

namespace Hstar.GuardedExport

open Observation Observation.Behavior ClosedLambda TestingLogic PlotkinFlat JointOracle
open PartrecCompiler (num encodeTerm encodeTerm_surjective)

local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "TOP" => (Top.top : Behavior)

variable {a b : Ty}

private def decode (a : Ty) (n : Nat) : a.Value := (Encodable.decode n).getD default

private theorem primrec_decode (a : Ty) : Primrec (decode a) :=
  Primrec.option_getD_default.comp Primrec.decode

private theorem decode_encode (a : Ty) (x : a.Value) : decode a (Encodable.encode x) = x := by
  simp [decode]

private def branch (edge : Behavior) : Behavior :=
  lam2 (cst edge ⋆ v1 ⋆ (cst encP ⋆ v0) ⋆ cst I ⋆ cst ⊥)

private theorem exists_branch (e : Expr (.prod a b) .bool) :
    ∃ f : Behavior, ∀ n t, app (app f (num n)) (quote t) =
      if e.eval (decode a n, decode b (encodeTerm t)) then I else ⊥ := by
  have hp := e.primrec_eval.comp (((primrec_decode a).comp Primrec.fst).pair
    ((primrec_decode b).comp Primrec.snd))
  obtain ⟨edge, he⟩ := QLess.Trees.exists_computesChild (hp.comp Primrec.unpair).to_comp
  refine ⟨branch edge, fun n t => ?_⟩
  have hb : app (app (branch edge) (num n)) (quote t) =
      app (app (app (app edge (num n)) (app encP (quote t))) I) ⊥ := by unfold branch; beta
  rw [hb, encP_quote, he]
  simp only [Nat.unpair_pair]
  split_ifs <;> simp only [k_apply, falseSelector_apply]

private theorem encode_nat (n : Nat) : Ty.nat.encode n = num n := by
  change Testable.numeral n = _
  induction n with
  | zero => rfl
  | succ n ih => rw [Testable.numeral, num, ih]

open Classical in
private theorem exists_test (e : Expr (.prod a b) .bool) :
    ∃ t : Behavior, IsTest t ∧ ∀ x n, app Ty.nat.testable.cast x = Ty.nat.encode n →
      app t x = if ∃ y, e.eval (decode a n, y) = true then I else ⊥ := by
  obtain ⟨f, hf⟩ := exists_branch e
  let g := lam1 (cst each ⋆ (cst f ⋆ (cst Ty.nat.testable.cast ⋆ v0)))
  refine ⟨app testType g, isTest_testType_apply _, fun x n hx => ?_⟩
  have hg : app g x = app each (app f (app Ty.nat.testable.cast x)) := by unfold g; beta
  rw [testType_apply, hg, hx, encode_nat]
  split_ifs with h
  · obtain ⟨y, hy⟩ := h
    obtain ⟨t, ht⟩ := encodeTerm_surjective (Encodable.encode y)
    have he : app each (app f (num n)) = I := by
      apply le_antisymm
      · apply each_le.mpr
        intro u
        rw [hf]
        split_ifs <;> simp
      · have hl := le_each (app f (num n)) t
        rwa [hf, ht, decode_encode, hy, ite_eq_left rfl] at hl
    rw [he, QLess.rawSemi_idB]
  · have he : app each (app f (num n)) = ⊥ := by
      apply le_bot_iff.mp
      apply each_le.mpr
      intro t
      rw [hf, ite_eq_right (fun ht => h ⟨_, ht⟩)]
    rw [he, QLess.rawSemi_bot]

/-- The existential search is pure. Only the outer universal uses the oracle. -/
theorem exists_forallExists_test (e : Expr (.prod a b) .bool) :
    ∃ t : Behavior, IsTest t ∧
      meaning (subtestOracle (quoted Ty.nat.guard) (quoted t)) =
        QLess.verdict (∀ x, ∃ y, e.eval (x, y) = true) := by
  classical
  obtain ⟨t, ht, spec⟩ := exists_test e
  refine ⟨t, ht, ?_⟩
  have hd {x} (hx : Passes Ty.nat.guard x) :=
    (Ty.nat.testable.total_iff _).mp (Ty.nat.total_cast_of_pass hx)
  have herr : ¬ SubtestError Ty.nat.guard t := by
    rintro ⟨x, hx, h⟩
    obtain ⟨n, hn⟩ := hd hx
    rw [spec x n hn] at h
    split_ifs at h
    · exact Verdict.identity_ne_top h
    · exact Behavior.bot_ne_top h
  rw [meaning_subtestOracle Ty.nat.isTest_guard ht, ite_eq_right herr, QLess.verdict]
  split_ifs with hf hp hp
  · obtain ⟨x, hx, h⟩ := hf
    obtain ⟨n, hn⟩ := hd hx
    rw [spec x n hn, ite_eq_left (hp _)] at h
    exact (identity_ne_bot h).elim
  · rfl
  · rfl
  · push Not at hp
    obtain ⟨x, hx⟩ := hp
    let n := Encodable.encode x
    apply False.elim
    refine hf ⟨_, Ty.nat.pass_guard_encode n, ?_⟩
    rw [spec _ n (Ty.nat.testable.total_encode n).1, show decode a n = x from decode_encode _ _]
    simp [hx]

def forallExistsOracle (e : Expr (.prod a b) .bool) : OTerm :=
  subtestOracle (quoted Ty.nat.guard) (quoted (exists_forallExists_test e).choose)

theorem meaning_forallExistsOracle (e : Expr (.prod a b) .bool) :
    meaning (forallExistsOracle e) = QLess.verdict (∀ x, ∃ y, e.eval (x, y) = true) :=
  (exists_forallExists_test e).choose_spec.2

/-- Drop the initial unit from the environment of the two quantifiers. -/
def forallExistsFormula (e : Expr (.prod a b) .bool) : Formula .unit :=
  .all a (.ex b (.atom (.comp e (.pair
    (.comp (.second .unit a) (.first (.prod .unit a) b)) (.second (.prod .unit a) b)))))

theorem forallExists_agrees (e : Expr (.prod a b) .bool) :
    QLess.sem QLess.qlessTable (forallExistsFormula e).sentence = meaning (forallExistsOracle e) := by
  rw [Formula.sentence_spec, meaning_forallExistsOracle]
  rfl

end Hstar.GuardedExport
