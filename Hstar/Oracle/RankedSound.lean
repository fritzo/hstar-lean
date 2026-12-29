module

public import Hstar.Oracle.RankedRules
import Hstar.Oracle.CompletedOrder

/-! # Soundness of the ranked proof calculus

Induction on target derivations needs the two decoder equations and a
source of the admitted tables. All variables range over completed inputs
subject only to the generated slots of their context.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow Generation
open Shallow.Basis (concrete bin_at tl_pair)
open Power (Ctx)
local notation "K" => embed (Algebra.denote Term.k)
variable {z s k : Completion}
local notation "L" => Enumerated.language z s (Splits.fold k)
local notation "R" => ranked z s k

theorem Proof.sound (h : Splits z s k) {A : Ctx → Query → Type} (ha : Admits z s A)
    {Γ : Ctx} {q : Query} (d : Proof R (Splits.fold k) A Γ q)
    {e : Completion} (he : Fits z s Γ e) : q.Accepts e := by
  have imp (p q : Query) (a : Completion) :
      ((R).imp p q).Accepts a ↔ (p.Accepts a → q.Accepts a) := Query.imp_at _ _ _
  have meet (p q : Query) (a : Completion) :
      ((R).meet p q).Accepts a ↔ p.Accepts a ∧ q.Accepts a := Query.meet_at _ _ _
  have eq (x y a : Completion) :
      ((R).eq x y).Accepts a ↔ app x a = app y a := Query.eq_at _ _ _
  induction d generalizing e with
  | k => simp only [imp]; exact fun hp _ => hp
  | dist => simp only [imp]; exact fun a b c => a c (b c)
  | dne => simp only [imp, neg_at, not_not]; exact id
  | pair => simp only [imp, meet]; exact fun a b => ⟨a,b⟩
  | left => simp only [imp, meet]; exact And.left
  | right => simp only [imp, meet]; exact And.right
  | mp _ _ i j => exact (imp _ _ _).mp (i he) (j he)
  | inst p d =>
    rw [imp, bind_at h, plug_at]
    exact fun a => a _ (Arg.value h d he)
  | distribute =>
    simp only [imp, bind_at h]
    exact fun a b x hx => a x hx (b x hx)
  | vac t p =>
    rw [imp, bind_at h]
    intro hp x _
    change (p.pull concrete.tl).Accepts (Completion.pair x e)
    rw [Query.pull_at, tl_pair]
    exact hp
  | gen _ ih =>
    rw [bind_at h]
    exact fun x hx => ih (he.push hx)
  | refl => rw [eq]
  | replace =>
    simp only [imp, eq, plug_at]
    intro e'
    rw [e']
    exact id
  | apart x =>
    rw [neg_at, eq]
    change app (comp s x) e ≠ app (app K z) e
    rw [comp_apply, k_apply]
    exact apart_at h _
  | cancel x y =>
    rw [imp, eq, eq]
    change app (comp s x) e = app (comp s y) e → _
    rw [comp_apply, comp_apply]
    exact cancel_at h
  | foldSeed f a x =>
    rw [eq]
    change app (concrete.bin (concrete.foldWith (Splits.fold k) f a) x (app K z)) e =
      app (comp f x) e
    rw [bin_at, comp_apply, k_apply, h.isFold.seed]
  | foldNext f a x y =>
    rw [eq]
    let t := concrete.foldWith (Splits.fold k) f a
    change app (concrete.bin t x (comp s y)) e =
      app (concrete.bin a (concrete.bin t x y) x) e
    rw [bin_at, bin_at, bin_at, comp_apply, h.isFold.next]
  | induct p => exact induct_at h p e
  | collect cert => exact (collect_at h _ _).mpr (ha cert e he)

theorem full_sound (h : Splits z s k) {Γ : Ctx} {q : Query}
    (d : Proof R (Splits.fold k) Unrestricted Γ q)
    {e : Completion} (he : Fits z s Γ e) : q.Accepts e :=
  d.sound h (admits_all h) he

end Hstar.Observation.Completion.Reflection
