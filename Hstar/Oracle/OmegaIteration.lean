module

import Hstar.Oracle.CountablePrograms
public import Hstar.Oracle.OmegaCertificate
import Hstar.Oracle.OmegaTower

/-! # Reflection along a countable well-founded relation

At each index every parameter in a model lies in a certified submodel
at every lower index. A fixed column also records a strictly increasing
chain of arithmetic domains along each chain in the relation.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Omega

open Generation Shallow
local notation "Z" => embed (Algebra.denote Term.k)
local notation "N" => embed (Algebra.denote Term.inr)
local notation "BOT" => embed (⊥ : Behavior)

def Progressive (u f : Completion) :=
  (∀ a, (∀ b, app (app u (digit b)) (digit a) = BOT → app f (digit b) = BOT) →
    app f (digit a) = BOT) → ∀ a, app f (digit a) = BOT

/-- A relation in this model passes full induction if it passes the test
on all sets of this model. -/
def Correct (p : Completion) :=
  ∀ u, inside p u → (∀ f, inside p f → Progressive u f) → ∀ f, Progressive u f

/-- In the ambient model we can additionally close under an arbitrary
countable family of operations. No internal name is assumed for them. -/
theorem with_choices (x y : Completion) (g : ℕ → Completion → Completion) :
    ∃ p, Certificate p ∧ inside p x ∧ inside p y ∧
      (∀ i e, inside p e → inside p (g i e)) ∧ Correct p ∧ Elementary (inside p) Z N := by
  classical
  have pick (n : ℕ) (e : Completion) :
      ∃ t, (∃ u, Holds n (app e u)) → Holds n (app e t) := by
    by_cases h : ∃ u, Holds n (app e u)
    · obtain ⟨t,ht⟩ := h
      exact ⟨t,fun _ => ht⟩
    exact ⟨BOT,fun e => (h e).elim⟩
  choose f hf using pick
  have bad (u : Completion) : ∃ t, Progressive u t → ∀ v, Progressive u v := by
    by_cases h : ∀ v, Progressive u v
    · exact ⟨BOT,fun _ => h⟩
    obtain ⟨v,hv⟩ := not_forall.mp h
    exact ⟨v,fun e => (hv e).elim⟩
  choose witness hw using bad
  let op (i : ℕ) := if i.unpair.1 = 0 then f i.unpair.2 else
    if i.unpair.1 = 1 then g i.unpair.2 else witness
  obtain ⟨M,hc,m,ma,mo⟩ := countable_closure (fun i => if i = 0 then x else y) op
  have acc : ∀ i, AccurateAt M i := by
    apply (accurate_iff m).mpr
    intro i e me h
    exact ⟨f i e, by simpa [op] using mo (Nat.pair 0 i) e me,hf i e h⟩
  obtain ⟨R,r⟩ := closed_rows m acc Splits.identity (m.finite _) (m.finite _) hc
  obtain ⟨p,hp,eq⟩ := pack hc m r
  refine ⟨p,hp,?_⟩
  unfold Correct
  rw [eq]
  exact ⟨ma 0,ma 1,fun i e me => by simpa [op] using mo (Nat.pair 1 i) e me,
    fun u mu b => hw u (b _ (by simpa [op] using mo (Nat.pair 2 0) u mu)),
    elementary m acc Splits.identity (m.finite _) (m.finite _) (m.finite _)⟩

variable {r : ℕ → ℕ → Prop}

theorem family (h : WellFounded r) (x : Completion) :
    ∃ f : ℕ → Completion → Completion, ∀ a y,
      Certificate (f a y) ∧ inside (f a y) x ∧ inside (f a y) y ∧
      (∀ b, r b a → ∀ e, inside (f a y) e → inside (f a y) (f b e)) ∧
      Correct (f a y) ∧ Elementary (inside (f a y)) Z N := by
  classical
  choose pick hPick using with_choices x
  let step (a : ℕ) (s : ∀ b, r b a → Completion → Completion) :=
    fun y => pick y (fun b => if u : r b a then s b u else id)
  let f := h.fix (C := fun _ => Completion → Completion) step
  refine ⟨f,fun a y => ?_⟩
  have e : f a y = pick y (fun b => if _ : r b a then f b else id) := by
    exact congrFun (WellFounded.fix_eq h step a) y
  rw [e]
  obtain ⟨v,u,w,b,c⟩ := hPick y (fun b => if _ : r b a then f b else id)
  exact ⟨v,u,w,fun j hj t ht => by simpa [hj] using b j t ht,c⟩

def index (t : Completion) (a i : ℕ) := app (app t (digit a)) (digit i)

structure Tower (r : ℕ → ℕ → Prop) (x t : Completion) : Prop where
  model : ∀ a i, Certificate (index t a i)
  correct : ∀ a i, Correct (index t a i)
  contains : ∀ a i, inside (index t a i) x
  below : ∀ a i b, r b a → inside (index t a i) (index t b i)
  reflect : ∀ a i b, r b a → ∀ y, inside (index t a i) y →
    ∃ j, inside (index t a i) (index t b j) ∧ inside (index t b j) y

variable {x t : Completion}

theorem Tower.strict (h : Tower r x t) {a b : ℕ} (u : r b a) (i : ℕ) :
    Set.ofPred (domain (index t b i)) ⊂ Set.ofPred (domain (index t a i)) :=
  (h.model a i).strict (h.below a i b u)

theorem iterate (h : WellFounded r) (x : Completion) :
    ∃ t, Tower r x t ∧ ∀ a i, Elementary (inside (index t a i)) Z N := by
  obtain ⟨f,hf⟩ := family h x
  obtain ⟨M,hc,m,_,mf⟩ := countable_closure (fun _ => x) f
  obtain ⟨v,hv⟩ := hc.exists_surjective ⟨BOT,m.finite _⟩
  choose g hg using fun a => tabulate fun i => f a (v i).val
  obtain ⟨t,ht⟩ := tabulate g
  have eq (a i : ℕ) : index t a i = f a (v i).val := by rw [index,ht,hg]
  refine ⟨t,?_,fun a i => by rw [eq]; exact (hf _ _).2.2.2.2.2⟩
  constructor
  · intro a i
    rw [eq]
    exact (hf _ _).1
  · intro a i
    rw [eq]
    exact (hf _ _).2.2.2.2.1
  · intro a i
    rw [eq]
    exact (hf _ _).2.1
  · intro a i b u
    rw [eq,eq]
    exact (hf _ _).2.2.2.1 _ u _ (hf _ _).2.2.1
  intro a i b u y my
  rw [eq] at my
  have hy : M y := by
    obtain ⟨j,rfl⟩ := (inside_iff _ _).mp my
    exact m.ap (m.ap m.hd (mf _ _ (v i).property))
      (run_mem (m.finite _) (fun _ => m.ap (m.finite _)) j)
  obtain ⟨j,hj⟩ := hv ⟨y,hy⟩
  refine ⟨j,?_⟩
  rw [eq,eq,hj]
  exact ⟨(hf _ _).2.2.2.1 _ u _ my,(hf _ _).2.2.1⟩

end Hstar.Observation.Completion.Reflection.Omega
