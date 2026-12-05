module

public import Hstar.Polynomial.Types
import Hstar.Polynomial.Composition
import Hstar.Polynomial.HeadRepair
import Hstar.Polynomial.Inhabitants
import Hstar.StrictPairCompleteness

/-! The exact finite test for a composite of total Church polynomial
casts to equal DIV. The proof treats arbitrary handler counts. -/

@[expose] public section

namespace Hstar.Polynomial
open Observation (Behavior Code HeadExpr)
open Observation.Behavior
open ReadbackScope (extend old bound)

private theorem old_val {m : Nat} (k : Nat) (i : Fin m) : (old k i).val = i.val + k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem cast_head_val {n m : Nat} (h : n = m) (p : HeadProgram n) :
    (_root_.cast (congrArg HeadProgram h) p).head.val = p.head.val := by cases h; rfl

private theorem cast_args_length {n m : Nat} (h : n = m) (p : HeadProgram n) :
    (_root_.cast (congrArg HeadProgram h) p).args.length = p.args.length := by cases h; rfl

private theorem prepared_head {n : Nat} (p : HeadProgram n) (m : Nat) :
    (p.forSignature m).head.val = p.head.val + (m - n) := by
  unfold HeadProgram.forSignature
  rw [cast_head_val (by omega), HeadProgram.eta, old_val]

private theorem prepared_length {n : Nat} (p : HeadProgram n) (m : Nat) :
    (p.forSignature m).args.length = p.args.length + (m - n) := by
  unfold HeadProgram.forSignature
  rw [cast_args_length (by omega)]
  simp [HeadProgram.eta]

private def constructorHead {n : Nat} (i : Fin n) (xs : List Code) : HeadProgram n :=
  ⟨i, xs.map HeadExpr.const⟩

private theorem constructorHead_denote {n : Nat} (i : Fin n) (xs : List Code) :
    Algebra.denote (constructorHead i xs).term = constructorValue i (xs.map ofCode) := by
  apply eq_of_applyList_fin n
  intro env
  rw [HeadProgram.apply, constructorValue_apply]
  simp [constructorHead, List.map_map, Function.comp_def, HeadExpr.eval]

/-- Indices are counted from the last handler. Compatibility means the same
handler is selected in application order and the residual arities agree. -/
def CompatibleSlot {m n : Nat} (a : Fin m → Nat) (b : Fin n → Nat) (i : Fin n) : Prop :=
  ∃ j : Fin m, i.val + m = j.val + n ∧ a j + n = b i + m

private theorem compatible_of_valid {m n : Nat} (a : Fin m → Nat) (b : Fin n → Nat)
    (i : Fin n) (xs : List Code) (hx : xs.length = b i)
    (hv : Valid a (constructorValue i (xs.map ofCode))) : CompatibleSlot a b i := by
  let p := constructorHead i xs
  let q := p.forSignature m
  have hq : Valid a (Algebra.denote q.term) := by
    rw [show (Algebra.denote q.term : Behavior) = Algebra.denote p.term from p.forSignature_denote m,
      constructorHead_denote]
    exact hv
  obtain ⟨j, hj, hl⟩ := q.valid_shape a hq
  have hh := congrArg Fin.val hj
  change (p.forSignature m).head.val = (old (n - m) j).val at hh
  rw [prepared_head, old_val] at hh
  change (p.forSignature m).args.length = _ at hl
  rw [prepared_length] at hl
  change i.val + (m - n) = _ at hh
  have hlen : p.args.length = b i := by simpa [p, constructorHead] using hx
  rw [hlen] at hl
  exact ⟨j, by omega, by omega⟩

private theorem cast_args_replicate {m n l : Nat} (h : m = n) (p : HeadProgram m)
    (c : Code) (hp : p.args = List.replicate l (.const c)) :
    (_root_.cast (congrArg HeadProgram h) p).args = List.replicate l (.const c) := by
  cases h
  exact hp

private theorem valid_bot_of_compatible {m n : Nat} (a : Fin m → Nat) (b : Fin n → Nat)
    (i : Fin n) (hc : CompatibleSlot a b i) :
    Valid a (constructorValue i (List.replicate (b i) Bot.bot)) := by
  obtain ⟨j, hpos, harity⟩ := hc
  let c : Code := .bot
  let xs := List.replicate (b i) c
  let p := constructorHead i xs
  let q := p.forSignature m
  have hq : Valid a (Algebra.denote q.term) := by
    have hh : q.head = old (n - m) j := by
      apply Fin.ext
      change (p.forSignature m).head.val = _
      rw [prepared_head, old_val]
      change i.val + (m - n) = _
      omega
    have hl : q.args.length = a j + (n - m) := by
      change (p.forSignature m).args.length = _
      rw [prepared_length]
      have hp : p.args.length = b i := by simp [p, constructorHead, xs]
      rw [hp]
      omega
    apply q.valid_of_forwarding a j hh hl
    intro z zs
    by_cases hmn : m ≤ n
    · have hargs : q.args = List.replicate (b i) (.const c) := by
        change (p.forSignature m).args = _
        unfold HeadProgram.forSignature
        apply cast_args_replicate (by omega)
        simp [HeadProgram.eta, Nat.sub_eq_zero_of_le hmn, p, constructorHead, xs, HeadExpr.rename]
      rw [hargs, List.drop_replicate, List.map_replicate]
      have hlen : b i - a j = n - m := by omega
      rw [hlen]
      have hbot : HeadExpr.eval (eraseEnv a (n - m) z zs) (.const c) = Bot.bot := rfl
      rw [hbot]
      apply List.forall₂_of_length_eq_of_get (by simp)
      intro idx hleft hright
      simp only [List.get_eq_getElem, List.getElem_replicate]
      exact _root_.bot_le
    · have hk : n - m = 0 := by omega
      have hdrop : q.args.drop (a j) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop]
      simp [hk]
  rw [show (Algebra.denote q.term : Behavior) = Algebra.denote p.term from p.forSignature_denote m,
    constructorHead_denote] at hq
  change Valid a (constructorValue i (List.replicate (b i) (ofCode .bot)))
  simpa [p, xs, c] using hq

instance {m n : Nat} (a : Fin m → Nat) (b : Fin n → Nat) (i : Fin n) :
    Decidable (CompatibleSlot a b i) :=
  inferInstanceAs (Decidable (∃ j : Fin m, i.val + m = j.val + n ∧ a j + n = b i + m))

/-- The complete finite test for absorption to DIV for total signatures. -/
theorem raw_comp_eq_div_iff {m n : Nat} (a : Fin m → Nat) (b : Fin n → Nat) :
    Algebra.comp (raw a) (raw b) = div ↔ ∀ i, ¬ CompatibleSlot a b i := by
  constructor
  · intro he i hc
    let xs : List Behavior := List.replicate (b i) Bot.bot
    let v := constructorValue i xs
    have hv : Valid a v := valid_bot_of_compatible a b i hc
    have hfix : app (raw b) v = v := constructorValue_fixed i xs (by simp [xs])
    have hne : v ≠ Bot.bot := by
      intro hb
      have hh := constructorValue_apply i xs (fun _ => (Top.top : Behavior))
      change applyList v _ = _ at hh
      rw [hb, applyList_bot, applyList_top] at hh
      exact _root_.bot_ne_top hh
    have h := congrArg (fun g => app g v) he
    rw [Behavior.comp_apply, hfix, div_eq_top_of_ne_bot hne] at h
    exact (cast a).not_top_of_valid hv h
  · intro h
    apply (cast b).comp_eq_div_of_rejects_constructors (raw a) (cast a).bot (cast a).top
    intro v i xs hlen he
    have hv : v = constructorValue i xs := by
      apply eq_of_applyList_fin n
      intro env
      rw [he, constructorValue_apply]
    subst v
    obtain ⟨cs, rfl⟩ := ofCode_surjective.list_map xs
    apply (cast a).rejects_invalid
    intro hvalid
    exact h i (compatible_of_valid a b i cs (by simpa only [List.length_map] using hlen) hvalid)

end Hstar.Polynomial
