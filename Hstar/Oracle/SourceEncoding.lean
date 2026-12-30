module

public import Hstar.Oracle.SourceOrder
public import Hstar.Oracle.SourceSyntax

/-! # Eliminating one and strict order

The translation commutes with simultaneous substitution of numerical terms
and set variables. Its interpretation agrees with the source on every
assignment of natural numbers and subsets of natural numbers.
-/

@[expose] public section
namespace Hstar.Power.Source
open Base
variable {Γ Δ : Ctx} {s : Base}

def Object.encode {s : Base} : Object Γ s → Term Γ s
  | .var i => .var i
  | .zero => .zero
  | .one => .succ .zero
  | .add a b => .add a.encode b.encode
  | .mul a b => .mul a.encode b.encode

def Formula.encode {Γ : Ctx} : Formula Γ → Pred Γ
  | .eq a b => .eq a.encode b.encode
  | .lt a b => less a.encode b.encode
  | .mem a b => .mem a.encode b.encode
  | .neg p => Power.neg p.encode
  | .and p q => .meet p.encode q.encode
  | .or p q => disj p.encode q.encode
  | .imp p q => .imp p.encode q.encode
  | .iff p q => iffOf p.encode q.encode
  | .all t p => .all t p.encode
  | .ex t p => someOf t p.encode

theorem Object.encode_rename (a : Object Γ s) (r : Ren Γ Δ) :
    (a.rename r).encode = ren r a.encode := by
  induction a <;> simp only [rename, encode, ren, *]

theorem Formula.encode_rename (p : Formula Γ) (r : Ren Γ Δ) :
    (p.rename r).encode = ren r p.encode := by
  induction p generalizing Δ <;> simp only [rename, encode, Object.encode_rename,
    someOf, iffOf, disj, Power.neg, ren, ren_less, *]

theorem Formula.encode_shift (p : Formula Γ) (s : Base) :
    (p.shift s).encode = wk s p.encode := encode_rename p _

theorem map_encode_shift (l : List (Formula Γ)) (s : Base) :
    (l.map (Formula.shift s)).map Formula.encode = (l.map Formula.encode).map (wk s) := by
  simp only [List.map_map, Function.comp_def, Formula.encode_shift]

def Subst.encode (σ : Subst Γ Δ) : Sub Γ Δ := fun i => (σ i).encode

theorem Subst.encode_lift (σ : Subst Γ Δ) (t : Base) :
    @Subst.encode _ _ (Subst.lift t σ) = @upSub _ _ t (Subst.encode σ) := by
  funext s i
  cases i with
  | here => rfl
  | there => exact Object.encode_rename _ _

theorem Object.encode_substitute (a : Object Γ s) (σ : Subst Γ Δ) :
    (a.substitute σ).encode = sub (Subst.encode σ) a.encode := by
  induction a <;> simp only [substitute, encode, sub, *]
  rfl

theorem Formula.encode_substitute (p : Formula Γ) (σ : Subst Γ Δ) :
    (p.substitute σ).encode = sub (Subst.encode σ) p.encode := by
  induction p generalizing Δ <;> simp only [substitute, encode, Object.encode_substitute,
    someOf, iffOf, disj, Power.neg, sub, sub_less, *, Subst.encode_lift]

theorem Formula.encode_fill (p : Formula (s :: Γ)) (a : Object Γ s) :
    (p.fill a).encode = atTerm p.encode a.encode := by
  have h : @Subst.encode _ _ (Subst.first a) = @plug _ _ a.encode := by
    funext t i
    cases i <;> rfl
  rw [fill, encode_substitute, h, atTerm]

theorem Object.eval_encode (a : Object Γ s) (ρ : Env Γ) :
    eval ρ a.encode = a.value ρ := by
  induction a <;> simp only [encode, eval, value, *]

theorem holds_someOf (p : Pred (s :: Γ)) (ρ : Env Γ) :
    Holds ρ (someOf s p) ↔ ∃ x : Val s, Holds (push ρ x) p := by
  change (¬∀ x : Val s, ¬Holds (push ρ x) p) ↔ _
  simp only [not_forall, Classical.not_not]

theorem holds_less (a b : Term Γ num) (ρ : Env Γ) :
    Holds ρ (less a b) ↔ (eval ρ a : Nat) < eval ρ b := by
  rw [less, holds_someOf]
  simp only [Holds, gap, eval, eval_wk, head, push]
  constructor
  · rintro ⟨k, hk⟩
    rw [← hk]
    exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
  · intro h
    obtain ⟨k, hk⟩ := Nat.le.dest h
    exact ⟨k, (Nat.succ_add _ k).symm.trans hk⟩

theorem Formula.meaning (p : Formula Γ) (ρ : Env Γ) :
    Holds ρ p.encode ↔ p.trueAt ρ := by
  induction p with
  | eq | mem => simp only [Holds, encode, eval, Object.eval_encode, trueAt]
  | lt => rw [encode, holds_less, Object.eval_encode, Object.eval_encode, trueAt]
  | neg p ih => exact not_congr (ih ρ)
  | and p q hp hq => exact and_congr (hp ρ) (hq ρ)
  | or p q hp hq =>
    change (¬Holds ρ p.encode → Holds ρ q.encode) ↔ (p.trueAt ρ ∨ q.trueAt ρ)
    rw [hp, hq]
    exact Classical.or_iff_not_imp_left.symm
  | imp p q hp hq => exact imp_congr (hp ρ) (hq ρ)
  | iff p q hp hq =>
    change ((Holds ρ p.encode → Holds ρ q.encode) ∧ (Holds ρ q.encode → Holds ρ p.encode)) ↔ _
    rw [hp, hq, trueAt]
    exact iff_iff_implies_and_implies.symm
  | all _ p ih => exact forall_congr' fun _ => ih _
  | ex _ p ih => exact (holds_someOf _ _).trans (exists_congr fun _ => ih _)

end Hstar.Power.Source
