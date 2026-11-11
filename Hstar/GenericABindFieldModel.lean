module

public import Hstar.GenericABindMarkers
public import Hstar.GenericABindFlat

/-! A finite test list describes one shared exact retraction per section
name. Rigid names are interpreted by TOP or by a distinct field box. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Behavior)
open Observation.Behavior
open ABindFieldBoxes

abbrev Tests := List (Nat × Behavior)

def Tests.Safe (budget : Nat) (ts : Tests) : Prop :=
  ∀ t ∈ ts, SafeTest ((Label.sec t.1).width budget) t.2

def Tests.Fits (budget : Nat) (ts : Tests) (r : Nat → Behavior) : Prop :=
  (∀ a, decode ((Label.sec a).width budget) ≤ r a) ∧ ∀ t ∈ ts, t.2 ≤ r t.1

theorem Tests.safe_nil (budget : Nat) : Tests.Safe budget [] := by simp [Tests.Safe]

theorem Tests.safe_append {budget : Nat} {xs ys : Tests} (hx : xs.Safe budget) (hy : ys.Safe budget) :
    (xs ++ ys).Safe budget := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hx t h
  · exact hy t h

theorem Tests.safe_cons {budget a : Nat} {d : Behavior} {ts : Tests}
    (hd : SafeTest ((Label.sec a).width budget) d) (ht : ts.Safe budget) :
    Tests.Safe budget ((a, d) :: ts) := by
  intro t h
  rcases List.mem_cons.mp h with rfl | h
  · exact hd
  · exact ht t h

theorem Tests.Fits.left {budget : Nat} {xs ys : Tests} {r : Nat → Behavior}
    (h : Tests.Fits budget (xs ++ ys) r) : Tests.Fits budget xs r :=
  ⟨h.1, fun t ht => h.2 t (List.mem_append_left _ ht)⟩

theorem Tests.Fits.right {budget : Nat} {xs ys : Tests} {r : Nat → Behavior}
    (h : Tests.Fits budget (xs ++ ys) r) : Tests.Fits budget ys r :=
  ⟨h.1, fun t ht => h.2 t (List.mem_append_right _ ht)⟩

theorem Tests.Fits.tail {budget : Nat} {t : Nat × Behavior} {ts : Tests} {r : Nat → Behavior}
    (h : Tests.Fits budget (t :: ts) r) : Tests.Fits budget ts r :=
  ⟨h.1, fun a ha => h.2 a (List.mem_cons_of_mem _ ha)⟩

theorem Tests.Fits.head {budget : Nat} {t : Nat × Behavior} {ts : Tests} {r : Nat → Behavior}
    (h : Tests.Fits budget (t :: ts) r) : t.2 ≤ r t.1 :=
  h.2 t List.mem_cons_self

def Tests.forName (ts : Tests) (a : Nat) : List Behavior :=
  (ts.filter (fun t => t.1 == a)).map Prod.snd

def Tests.realize (budget : Nat) (ts : Tests) (a : Nat) : Behavior :=
  retraction ((Label.sec a).width budget) (ts.forName a)

theorem Tests.realize_fits (budget : Nat) (ts : Tests) : ts.Fits budget (ts.realize budget) := by
  refine ⟨fun _ => decode_le_retraction _ _, ?_⟩
  intro t ht
  exact test_le_retraction (List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, by simp⟩, rfl⟩)

theorem Tests.realize_exact {budget : Nat} {ts : Tests} (hs : ts.Safe budget) (a : Nat) :
    Algebra.comp (ts.realize budget a) (pack ((Label.sec a).width budget)) =
      (Algebra.denote .identity : Behavior) := by
  apply retraction_exact
  intro t ht
  obtain ⟨⟨b, s⟩, hmem, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hb, he⟩ := List.mem_filter.mp hmem
  have eq : b = a := by simpa only [beq_iff_eq] using he
  subst b
  exact hs (a, s) hb

theorem Tests.Fits.top {budget : Nat} {ts : Tests} {r : Nat → Behavior} (hf : ts.Fits budget r)
    (a : Nat) : app (r a) ⊤ = ⊤ :=
  _root_.le_top.antisymm ((decode_top _).symm.le.trans (app_mono (hf.1 a) le_rfl))

def atomValue (budget : Nat) (r : Nat → Behavior) (v : Nat → Bool) : Atom → Behavior
  | .retract a => r a
  | .sec a => pack ((Label.sec a).width budget)
  | .rigid a => rigidValue budget v a

/-- Concrete interpretation of flat machine syntax. The scoping premise
`FlatAt` excludes variables and the unhandled binders. -/
def Expr.evalFlat (env : Atom → Behavior) : Expr 0 → Behavior
  | .code c => ofCode c
  | .atom a => env a
  | .app f x => Observation.Behavior.app (f.evalFlat env) (x.evalFlat env)
  | _ => ⊥

def assignBinders (v : Nat → Bool) (ns : List Nat) (focus : Option Nat) : Nat → Bool :=
  fun a => if a ∈ ns then focus == some a else v a

theorem assignBinders_outside {v : Nat → Bool} {ns : List Nat} {focus : Option Nat} {a : Nat}
    (h : a ∉ ns) : assignBinders v ns focus a = v a := by
  simp [assignBinders, h]

theorem assignBinders_focus {v : Nat → Bool} {ns : List Nat} {a : Nat}
    (h : a ∈ ns) : assignBinders v ns (some a) a = true := by
  simp [assignBinders, h]

theorem assignBinders_none (budget : Nat) (v : Nat → Bool) (ns : List Nat) :
    ns.map (rigidValue budget (assignBinders v ns none)) = List.replicate ns.length ⊤ := by
  rw [← List.map_const]
  apply List.map_congr_left
  intro a ha
  simp [rigidValue, assignBinders, ha]

theorem FlatAt.eval_agree {next : Nat} {t : Expr 0} (ht : FlatAt next t)
    {w : Nat} {r : Nat → Behavior} {u v : Nat → Bool}
    (hv : ∀ a, a < next → u a = v a) :
    t.evalFlat (atomValue w r u) = t.evalFlat (atomValue w r v) := by
  induction ht with
  | code => simp only [Expr.evalFlat]
  | atom a ha =>
    cases a with
    | rigid a => simp [Expr.evalFlat, atomValue, rigidValue, hv a ha]
    | retract | sec => simp only [Expr.evalFlat, atomValue]
  | app _ _ hf hx => rw [Expr.evalFlat, Expr.evalFlat, hf, hx]

theorem FlatAt.eval_round {next : Nat} {t : Expr 0} (ht : FlatAt next t)
    (w : Nat) (r : Nat → Behavior) (v : Nat → Bool) (ns : List Nat) :
    (t.round ns).evalFlat (atomValue w r v) =
      t.evalFlat (atomValue w r (assignBinders v ns none)) := by
  induction ht with
  | code => simp only [Expr.round, Expr.evalFlat]
  | atom a _ =>
    cases a with
    | rigid a =>
      by_cases ha : a ∈ ns
      · simp [Expr.round, Expr.evalFlat, atomValue, rigidValue, assignBinders, ha]
        rfl
      · simp [Expr.round, Expr.evalFlat, atomValue, rigidValue, assignBinders, ha]
    | retract | sec => simp only [Expr.round, Expr.evalFlat, atomValue]
  | app _ _ hf hx => rw [Expr.round, Expr.evalFlat, Expr.evalFlat, hf, hx]

theorem FlatAt.eval_round_inert {next : Nat} {t : Expr 0} (ht : FlatAt next t)
    {w : Nat} {r : Nat → Behavior} {v : Nat → Bool} {ns : List Nat}
    (hv : ∀ a ∈ ns, v a = false) :
    (t.round ns).evalFlat (atomValue w r v) = t.evalFlat (atomValue w r v) := by
  rw [ht.eval_round]
  apply ht.eval_agree
  intro a _
  by_cases ha : a ∈ ns
  · simp [assignBinders, ha, hv a ha]
  · exact assignBinders_outside ha

end Hstar.GenericABind
