module

public import Hstar.Oracle.OpenPure
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.OpenTranslate
public import Hstar.Oracle.BoundPairs
import Hstar.Oracle.HornZeros

/-! # Uniform Horn discharge over a principal ideal -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Cut.Sections
open Ground OpenModel

local notation "K" => embed (Algebra.denote Term.k)
local notation "BOT" => embed (⊥ : Behavior)
local notation "V" => embed (Algebra.denote Term.closure)

theorem const_inj {x y : Completion} (h : app K x = app K y) : x = y := by
  simpa only [k_apply] using congrArg (fun f => app f BOT) h

theorem const_ne_pair (v x y : Completion) : app K v ≠ pair x y := by
  intro h
  have all (a : Completion) : v = a := by
    have e := congrArg (fun f => app f (app K (app K a))) h
    simpa only [Horn.pair_at, k_apply] using e
  exact distinct_tags.distinct ((all _).symm.trans (all _))

/-- Atoms of the old theory are pairs. Constants can express order constraints. -/
def atom (d x : Completion) := db x ∨ ∃ y, x = app K y ∧ y ≤ d

theorem atom_pair (d x y : Completion) : atom d (pair x y) ↔ db (pair x y) := by
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨v,e,_⟩)
  · exact h
  exact (const_ne_pair v x y e.symm).elim

theorem atom_const (d x : Completion) : atom d (app K x) ↔ x ≤ d := by
  refine ⟨?_,fun h => Or.inr ⟨x,rfl,h⟩⟩
  rintro (⟨_,_,e,_⟩ | ⟨_,e,h⟩)
  · exact (const_ne_pair _ _ _ e.symm).elim
  exact (const_inj e).symm ▸ h

def pack (xs : List Completion) (v : Completion) := xs.foldr pair (app K v)

def valid (d z : Completion) :=
  ∀ xs v, z = pack xs v → (∀ a ∈ xs, atom d a) → atom d v

theorem valid_pack (d : Completion) (xs : List Completion) (v : Completion) :
    valid d (pack xs v) ↔ ((∀ a ∈ xs, atom d a) → atom d v) := by
  refine ⟨fun h => h xs v rfl, ?_⟩
  induction xs with
  | nil =>
    intro h ys w e
    cases ys with
    | nil => rw [← const_inj e]; exact h
    | cons => exact (const_ne_pair _ _ _ e).elim
  | cons a xs ih =>
    intro h ys w e hs
    cases ys with
    | nil => exact (const_ne_pair _ _ _ e.symm).elim
    | cons b ys =>
      obtain ⟨rfl,hr⟩ := pair_eq.mp e
      rw [List.forall_mem_cons] at hs
      exact ih (fun t => h (List.forall_mem_cons.mpr ⟨hs.1,t⟩)) ys w hr hs.2

theorem valid_const (d x : Completion) : valid d (app K x) ↔ atom d x := by
  simpa [pack] using valid_pack d [] x

/-- A single open judgment. Its interpretation need not be continuous. -/
def good (d f : Completion) := ∀ t, t ≤ d → valid d (app f t)

theorem guard_iff (d g : Completion) :
    good d (comp K (comp K g)) ↔ app g d ≤ d := by
  simp only [good, comp_apply, valid_const, atom_const]
  exact ⟨fun h => h d le_rfl,fun h _ ht => (app_mono le_rfl ht).trans h⟩

theorem closure_iff (d g : Completion) : app (app V g) d = d ↔ app g d ≤ d := by
  refine ⟨fun h => ?_,closure_fixed⟩
  simpa only [h] using map_closure_le g d

def body (c : Clause Completion) := c.inputs.foldr push (comp K c.output)

theorem body_at (c : Clause Completion) (t : Completion) :
    app (body c) t = pack (c.inputs.map (fun f => app f t)) (app c.output t) := by
  obtain ⟨xs,v⟩ := c
  change app (xs.foldr push (comp K v)) t = pack _ _
  induction xs with
  | nil => exact comp_apply _ _ _
  | cons a xs ih => exact (push_at _ _ _).trans (congrArg (pair _) ih)

def seed (l : Label) := body (Ground.rule lifted (comp hd tl) (comp tl tl) l)

theorem seed_at (l : Label) (t : Completion) :
    app (seed l) t =
      let c := Ground.rule frame (app hd (app tl t)) (app tl (app tl t)) l
      pack c.inputs c.output := by
  rw [seed, body_at]
  exact congrArg (fun c => pack c.inputs c.output)
    ((at_rule l (comp hd tl) (comp tl tl) t).trans (by rw [comp_apply, comp_apply]))

set_option maxHeartbeats 600000 in
-- Normalize all 43 templates, including the expanded substitution and induction terms.
theorem finite_seed (l : Label) : FiniteTerm (seed l) := by
  cases l
  case' adj b => cases b
  case' inst b => cases b
  case' counit b => cases b
  all_goals
    simp only [seed, Ground.rule, body, List.foldr_cons,
    List.foldr_nil, raw, ctx, lookup, fits, seq, Frame.empty, Frame.extend,
    Frame.collect, Frame.progress, Frame.suc, Frame.mul, Frame.add, Frame.row, Frame.zero,
    Frame.allNat, Frame.all, Frame.num, Frame.eq, Frame.ann, Frame.unit, Frame.deny, Frame.imp,
    Frame.neg, Frame.both, Frame.bot, Frame.inst, Frame.insert, Frame.liftEnv, Frame.shift,
    Frame.quant, Bool.false_eq_true, ↓reduceIte, lifted, frame, point, pushCode, nodeCode,
    wrapCode, push, hd, tl, comp,
    tag, pair, numeral, app_embed]
    apply finite_embed

/-- Only reindexing and cut have premises. -/
structure Closed (d : Completion) (p : Completion → Prop) : Prop where
  start : ∀ l, p (seed l)
  bound : p (comp K K)
  reindex : ∀ f g, p f → app g d ≤ d → p (comp f g)
  cut : ∀ f g, p (comp K f) → p (push f g) → p g

theorem atom_rules (d : Completion) : frame.Rules (atom d) := by
  apply (rules_iff _ _).mpr
  intro l x y
  have h := (rules_iff _ _).mp model l x y
  have hh (a b : Completion) : atom d (frame.pair a b) ↔ db (frame.pair a b) :=
    atom_pair d a b
  cases l <;> simp only [Ground.rule, Clause.valid, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, raw, ctx, lookup, fits,
    Ground.seq, hh] at h ⊢ <;> exact h

theorem checked (d : Completion) : Closed d (good d) := by
  constructor
  · intro l t _
    rw [seed_at, valid_pack]
    exact (rules_iff _ _).mp (atom_rules d) _ _ _
  · intro t ht
    rwa [comp_apply, valid_const, atom_const]
  · intro f g h hg t ht
    rw [comp_apply]
    exact h _ ((app_mono le_rfl ht).trans hg)
  intro f g hf hg t ht xs v e hs
  have h := hg t ht
  rw [push_at] at h
  have a := hf t ht
  rw [comp_apply, valid_const] at a
  exact h (app f t :: xs) v (congrArg (pair _) e) (List.forall_mem_cons.mpr ⟨a,hs⟩)

/-- An arbitrary substitution can leave its order condition as an open premise. -/
theorem conditional {d f : Completion} (hf : good d f) (g : Completion) :
    good d (push (comp K g) (comp f g)) := by
  intro t _ xs v e hs
  rw [push_at, comp_apply, comp_apply] at e
  cases xs with
  | nil => exact (const_ne_pair _ _ _ e.symm).elim
  | cons a xs =>
    obtain ⟨rfl,hr⟩ := pair_eq.mp e
    rw [List.forall_mem_cons] at hs
    exact hf _ ((atom_const _ _).mp hs.1) xs v hr hs.2

theorem pair_guard (r s : Completion) :
    good A (app K (app K (app K (pair r s)))) ↔
      comp r s ≤ embed (Algebra.denote Term.identity) := by
  simp only [good, k_apply, valid_const, atom_const, Horn.pair_le_iff]
  exact ⟨fun h => h A le_rfl,fun h _ _ => h⟩

theorem intersection_guard (d f g : Completion) :
    good d (comp K (comp K (app (app (embed (Algebra.denote Term.intersection)) f) g))) ↔
      good d (comp K (comp K f)) ∧ good d (comp K (comp K g)) := by
  rw [intersection_apply, guard_iff, guard_iff, guard_iff]
  have e : app (app V (f ⊔ g)) d ≤ d ↔ app (f ⊔ g) d ≤ d :=
    ⟨fun h => (closure_iff _ _).mp (le_antisymm h (le_closure _ _)),
      fun h => ((closure_iff _ _).mpr h).le⟩
  rw [e, sup_app, sup_le_iff]

variable {d : Completion} {p : Completion → Prop}

/-- Substitute the least closed extension of the shared parameter. -/
theorem Closed.orbit (h : Closed d p) {f g : Completion} (hf : p f) (hg : app g d ≤ d) :
    p (comp f (app V g)) :=
  h.reindex _ _ hf ((closure_iff _ _).mpr hg).le

theorem Closed.instantiate (h : Closed d p) {f t : Completion} (hf : p f) (ht : t ≤ d) :
    p (app K (app f t)) := by
  have e : comp f (app K t) = app K (app f t) := by
    apply ext_app
    intro a
    rw [comp_apply, k_apply, k_apply]
  rw [← e]
  exact h.reindex _ _ hf (by rwa [k_apply])

def accepts (p : Completion → Prop) (x : Completion) := p (app K (app K x))

theorem Closed.consume (h : Closed d p) {xs : List Completion} {v : Completion}
    (hp : p (app K (pack xs v))) (hs : ∀ x ∈ xs, accepts p x) : accepts p v := by
  induction xs with
  | nil => exact hp
  | cons a xs ih =>
    have e : app K (pack (a :: xs) v) = push (app K a) (app K (pack xs v)) := by
      apply ext_app
      intro t
      rw [k_apply, push_at, k_apply, k_apply]
      rfl
    rw [e] at hp
    have ha : comp K (app K a) = app K (app K a) := by
      apply ext_app
      intro t
      rw [comp_apply, k_apply, k_apply]
    exact ih (h.cut _ _ (ha.symm ▸ (show p (app K (app K a)) from hs a (by simp))) hp)
      (fun x hx => hs x (List.mem_cons_of_mem _ hx))

def Wide (d : Completion) := ∀ x, pair BOT x ≤ d

theorem wide_A : Wide A := by
  intro x
  rw [Horn.pair_le_iff]
  apply le_of_app_le
  intro y
  rw [comp_apply, bot_apply]
  exact embed_bot_le _

theorem wide_zero : Wide (embed (Algebra.denote boundPairs)) :=
  fun x => (Horn.zero_pair_iff _ _).mpr (bot_apply x)

/-- Fire one label on two functions of the same argument, before specialization. -/
theorem Closed.uniform (h : Closed d p) (w : Wide d) (l : Label) (x y : Completion) :
    p (body (Ground.rule lifted x y l)) := by
  have hg : app (push BOT (push x y)) d ≤ d := by
    rw [push_at, bot_apply]
    exact w _
  have e : comp (seed l) (push BOT (push x y)) = body (Ground.rule lifted x y l) := by
    apply ext_app
    intro t
    rw [comp_apply, seed_at, push_at, push_at, tl_pair, hd_pair, tl_pair, body_at]
    exact congrArg (fun c => pack c.inputs c.output) (at_rule l x y t).symm
  rw [← e]
  exact h.reindex _ _ (h.start l) hg

theorem Closed.shift (h : Closed A p) (x : Completion)
    (hx : p (comp K (raw lifted x))) : p (comp K (raw lifted (lifted.shift x))) :=
  h.cut _ _ hx (h.uniform wide_A .shift x BOT)

theorem Closed.expand (h : Closed d p) (w : Wide d) : frame.Rules (accepts p) := by
  apply (rules_iff _ _).mpr
  intro l x y
  have a := h.instantiate (h.start l) (w (pair x y))
  rw [seed_at, tl_pair, hd_pair, tl_pair] at a
  exact fun hs => h.consume a hs

end Hstar.Observation.Completion.Cut.Sections

namespace Hstar.Power
open Observation Completion Cut Ground OpenModel Sections

theorem section_translation {p : Completion → Prop} (h : Sections.Closed A p)
    {q : Pred []} (d : Deriv .full q) :
    Sections.accepts p (Ground.seq frame frame.empty frame.unit (frame.enc (lower q))) :=
  open_translation frame _ (h.expand wide_A) d

theorem section_sound (q : Pred [])
    (h : Sections.accepts (good A)
      (Ground.seq frame frame.empty frame.unit (frame.enc (lower q)))) :
    Holds (Γ := []) (fun v => nomatch v) q := by
  have a := h A le_rfl
  rw [k_apply, valid_const, Ground.seq] at a
  exact open_sound q ((atom_pair _ _ _).mp a)

end Hstar.Power
