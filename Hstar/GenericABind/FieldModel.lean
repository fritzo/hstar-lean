module

public import Hstar.A.BindPacking
public import Hstar.GenericABind.Scoped
public import Hstar.GenericABind.Semantics

/-! A finite test list describes one shared exact retraction per section
name. Rigid names are interpreted by TOP or by a distinct field box. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior
open ABindFieldBoxes

variable {ctor : Behavior} [Packing]

abbrev Tests := List (Nat × Behavior)

def Tests.Safe (budget : Nat) (ts : Tests) : Prop :=
  ∀ t ∈ ts, Packing.SafeTest ((Label.sec t.1).width budget) t.2 ∧ PreservesJoin t.2

def Tests.Fits (budget : Nat) (ts : Tests) (r : Nat → Behavior) : Prop :=
  (∀ a, Packing.decode ((Label.sec a).width budget) ≤ r a) ∧
    (∀ t ∈ ts, t.2 ≤ r t.1) ∧ ∀ a, Algebra.Admissible (r a) (Packing.sec ((Label.sec a).width budget))

theorem Tests.safe_nil (budget : Nat) : Tests.Safe budget [] := by simp [Tests.Safe]

theorem Tests.safe_append {budget : Nat} {xs ys : Tests} (hx : xs.Safe budget) (hy : ys.Safe budget) :
    (xs ++ ys).Safe budget := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hx t h
  · exact hy t h

theorem Tests.safe_cons {budget a : Nat} {d : Behavior} {ts : Tests}
    (hd : Packing.SafeTest ((Label.sec a).width budget) d) (hjoin : PreservesJoin d) (ht : ts.Safe budget) :
    Tests.Safe budget ((a, d) :: ts) := by
  intro t h
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨hd, hjoin⟩
  · exact ht t h

theorem Tests.Fits.left {budget : Nat} {xs ys : Tests} {r : Nat → Behavior}
    (h : Tests.Fits budget (xs ++ ys) r) : Tests.Fits budget xs r :=
  ⟨h.1, fun t ht => h.2.1 t (List.mem_append_left _ ht), h.2.2⟩

theorem Tests.Fits.right {budget : Nat} {xs ys : Tests} {r : Nat → Behavior}
    (h : Tests.Fits budget (xs ++ ys) r) : Tests.Fits budget ys r :=
  ⟨h.1, fun t ht => h.2.1 t (List.mem_append_right _ ht), h.2.2⟩

theorem Tests.Fits.tail {budget : Nat} {t : Nat × Behavior} {ts : Tests} {r : Nat → Behavior}
    (h : Tests.Fits budget (t :: ts) r) : Tests.Fits budget ts r :=
  ⟨h.1, fun a ha => h.2.1 a (List.mem_cons_of_mem _ ha), h.2.2⟩

theorem Tests.Fits.head {budget : Nat} {t : Nat × Behavior} {ts : Tests} {r : Nat → Behavior}
    (h : Tests.Fits budget (t :: ts) r) : t.2 ≤ r t.1 :=
  h.2.1 t List.mem_cons_self

def Tests.forName (ts : Tests) (a : Nat) : List Behavior :=
  (ts.filter (fun t => t.1 == a)).map Prod.snd

def Tests.realize (budget : Nat) (ts : Tests) (a : Nat) : Behavior :=
  Packing.retraction ((Label.sec a).width budget) (ts.forName a)

theorem Tests.realize_exact {budget : Nat} {ts : Tests} (hs : ts.Safe budget) (a : Nat) :
    Algebra.comp (ts.realize budget a) (Packing.sec ((Label.sec a).width budget)) =
      (Algebra.denote .identity : Behavior) := by
  apply Packing.retraction_exact
  intro t ht
  obtain ⟨⟨b, s⟩, hmem, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hb, he⟩ := List.mem_filter.mp hmem
  have eq : b = a := by simpa only [beq_iff_eq] using he
  subst b
  exact (hs (a, s) hb).1

theorem Tests.realize_preservesJoin {budget : Nat} {ts : Tests} (hs : ts.Safe budget) (a : Nat) :
    PreservesJoin (ts.realize budget a) := by
  apply Packing.retraction_preservesJoin
  intro t ht
  obtain ⟨⟨b, s⟩, hb, rfl⟩ := List.mem_map.mp ht
  exact (hs (b, s) (List.mem_filter.mp hb).1).2

theorem Tests.realize_fits {budget : Nat} {ts : Tests} (hs : ts.Safe budget) :
    ts.Fits budget (ts.realize budget) := by
  refine ⟨fun _ => Packing.decode_le_retraction _ _, ?_, fun a => (ts.realize_exact hs a).le⟩
  intro t ht
  exact Packing.test_le_retraction (List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, by simp⟩, rfl⟩)

theorem Tests.Fits.top {budget : Nat} {ts : Tests} {r : Nat → Behavior} (hf : ts.Fits budget r)
    (a : Nat) : app (r a) ⊤ = ⊤ :=
  _root_.le_top.antisymm ((Packing.decode_top _).symm.le.trans (app_mono (hf.1 a) le_rfl))

def atomValue (budget : Nat) (r : Nat → Behavior) (v : Nat → Bool) : Atom → Behavior
  | .retract a => r a
  | .sec a => Packing.sec ((Label.sec a).width budget)
  | .rigid a => rigidValue budget v a

/-- Concrete interpretation after all de Bruijn variables have been bound. -/
def Expr.evalClosedWith (ctor : Behavior) (env : Atom → Behavior) (t : Expr 0) : Behavior :=
  t.denoteWith ctor env Fin.elim0

def assignBinders (v : Nat → Bool) (ns : List Nat) (focus : Option Nat) : Nat → Bool :=
  fun a => if a ∈ ns then focus == some a else v a

omit [Packing] in
theorem assignBinders_outside {v : Nat → Bool} {ns : List Nat} {focus : Option Nat} {a : Nat}
    (h : a ∉ ns) : assignBinders v ns focus a = v a := by
  simp [assignBinders, h]

omit [Packing] in
theorem assignBinders_focus {v : Nat → Bool} {ns : List Nat} {a : Nat}
    (h : a ∈ ns) : assignBinders v ns (some a) a = true := by
  simp [assignBinders, h]

theorem assignBinders_none (budget : Nat) (v : Nat → Bool) (ns : List Nat) :
    ns.map (rigidValue budget (assignBinders v ns none)) = List.replicate ns.length ⊤ := by
  rw [← List.map_const]
  apply List.map_congr_left
  intro a ha
  simp [rigidValue, assignBinders, ha]

omit [Packing] in
theorem LiveAt.denote_congr_atoms {next n : Nat} {t : Expr n} (ht : LiveAt next t)
    {u v : Atom → Behavior} (hv : ∀ a, a.index < next → u a = v a)
    (env : Fin n → Behavior) : t.denoteWith ctor u env = t.denoteWith ctor v env := by
  induction ht with
  | var => simp only [Expr.denoteWith_var]
  | code => simp only [Expr.denoteWith_code]
  | atom a ha => simpa only [Expr.denoteWith_atom] using hv a ha
  | app _ _ hf hx => rw [Expr.denoteWith_app, Expr.denoteWith_app, hf, hx]
  | join _ _ hf hx => rw [Expr.denoteWith_join, Expr.denoteWith_join, hf, hx]
  | lam _ hb =>
    apply Observation.Behavior.ext
    intro x
    rw [Expr.denoteWith_lam_apply, Expr.denoteWith_lam_apply]
    exact hb _
  | bind _ hb =>
    rw [Expr.denoteWith_bind, Expr.denoteWith_bind]
    congr 1
    apply Observation.Behavior.ext
    intro retraction
    apply Observation.Behavior.ext
    intro sec
    rw [Expr.denoteWith_lam_apply, Expr.denoteWith_lam_apply, Expr.denoteWith_lam_apply, Expr.denoteWith_lam_apply]
    exact hb _

theorem LiveAt.denote_agree {next n : Nat} {t : Expr n} (ht : LiveAt next t)
    {w : Nat} {r : Nat → Behavior} {u v : Nat → Bool}
    (hv : ∀ a, a < next → u a = v a) (env : Fin n → Behavior) :
    t.denoteWith ctor (atomValue w r u) env = t.denoteWith ctor (atomValue w r v) env := by
  apply ht.denote_congr_atoms _ env
  intro a ha
  cases a with
  | rigid a => simp [atomValue, rigidValue, hv a ha]
  | retract | sec => rfl

theorem LiveAt.eval_agree {next : Nat} {t : Expr 0} (ht : LiveAt next t)
    {w : Nat} {r : Nat → Behavior} {u v : Nat → Bool}
    (hv : ∀ a, a < next → u a = v a) :
    t.evalClosedWith ctor (atomValue w r u) = t.evalClosedWith ctor (atomValue w r v) :=
  ht.denote_agree hv Fin.elim0

theorem LiveAt.denote_round {next n : Nat} {t : Expr n} (ht : LiveAt next t)
    (w : Nat) (r : Nat → Behavior) (v : Nat → Bool) (ns : List Nat) (env : Fin n → Behavior) :
    (t.round ns).denoteWith ctor (atomValue w r v) env =
      t.denoteWith ctor (atomValue w r (assignBinders v ns none)) env := by
  induction ht with
  | var => simp only [Expr.round, Expr.denoteWith_var]
  | code => simp only [Expr.round, Expr.denoteWith_code]
  | atom a _ =>
    cases a with
    | rigid a =>
      by_cases ha : a ∈ ns
      · simp [Expr.round, Expr.denoteWith_code, Expr.denoteWith_atom, atomValue, rigidValue, assignBinders, ha]
        rfl
      · simp [Expr.round, Expr.denoteWith_atom, atomValue, rigidValue, assignBinders, ha]
    | retract | sec => simp only [Expr.round, Expr.denoteWith_atom, atomValue]
  | app _ _ hf hx => rw [Expr.round, Expr.denoteWith_app, Expr.denoteWith_app, hf, hx]
  | join _ _ hf hx => rw [Expr.round, Expr.denoteWith_join, Expr.denoteWith_join, hf, hx]
  | lam _ hb =>
    apply Observation.Behavior.ext
    intro x
    rw [Expr.round, Expr.denoteWith_lam_apply, Expr.denoteWith_lam_apply]
    exact hb _
  | bind _ hb =>
    rw [Expr.round, Expr.denoteWith_bind, Expr.denoteWith_bind]
    congr 1
    apply Observation.Behavior.ext
    intro retraction
    apply Observation.Behavior.ext
    intro sec
    rw [Expr.denoteWith_lam_apply, Expr.denoteWith_lam_apply, Expr.denoteWith_lam_apply, Expr.denoteWith_lam_apply]
    exact hb _

theorem LiveAt.eval_round {next : Nat} {t : Expr 0} (ht : LiveAt next t)
    (w : Nat) (r : Nat → Behavior) (v : Nat → Bool) (ns : List Nat) :
    (t.round ns).evalClosedWith ctor (atomValue w r v) =
      t.evalClosedWith ctor (atomValue w r (assignBinders v ns none)) :=
  ht.denote_round w r v ns Fin.elim0

theorem LiveAt.eval_round_inert {next : Nat} {t : Expr 0} (ht : LiveAt next t)
    {w : Nat} {r : Nat → Behavior} {v : Nat → Bool} {ns : List Nat}
    (hv : ∀ a ∈ ns, v a = false) :
    (t.round ns).evalClosedWith ctor (atomValue w r v) = t.evalClosedWith ctor (atomValue w r v) := by
  rw [ht.eval_round]
  apply ht.eval_agree
  intro a _
  by_cases ha : a ∈ ns
  · simp [assignBinders, ha, hv a ha]
  · exact assignBinders_outside ha

end Hstar.GenericABind
