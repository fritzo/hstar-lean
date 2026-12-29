module

public import Hstar.Oracle.ScottFold
public import Hstar.Oracle.SelectorGuard
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # A shallow interpretation using only the enumeration and a fold

The enumeration determines both membership and the comparison guard. This
presentation has no numerical cast, totality test or built-in binary operations.
The source proof translation is uniform in the validity predicate.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Shallow
open Basis Generation

/-- Instantiate an explicit domain without changing any combinatory operation.
The unused slots for the old signature all contain identity. -/
def presentation (d g z s : Completion) : Basis Completion (some d) where
  ap := app
  dot := comp
  sub := concrete.sub
  le := (· ≤ ·)
  i := concrete.i
  k := concrete.k
  ci := box
  pr := concrete.pr
  unc := concrete.unc
  bot := concrete.bot
  top := concrete.top
  zero := z
  inr := s
  add := concrete.i
  mul := concrete.i
  natCast := concrete.i
  natTest := concrete.i
  natGuard := g
  le_refl := concrete.le_refl
  left := concrete.left
  right := concrete.right
  assoc := concrete.assoc
  distribute := concrete.distribute
  constant := concrete.constant
  fst := concrete.fst
  snd := concrete.snd
  under := concrete.under

/-- The fixed signature can be changed without affecting any fold rule. -/
theorem present_rules {d g z s e r : Completion} {V : Completion → Prop}
    (h : concrete.FoldRules V d g z s e r) :
    (presentation d g z s).FoldRules V d g z s e r :=
  ⟨⟨h.order_in, h.order_out, h.form_atom, h.form_imp, h.form_all, h.sub, h.mp,
    h.k_ax, h.s_ax, h.dne, h.gen, h.inst, h.vac, h.dist_all, h.leibniz⟩,
    h.form_d, h.guard_in, h.guard_out, h.collect_of_unequal, h.induction,
    h.cancel, h.separate, h.eq_refl, h.weaken, h.identity, h.constant, h.ignore,
    h.fold, h.fold_seed, h.fold_next, h.drop⟩

/-- The proof translation for an arbitrary shallow membership formula. -/
theorem presented_closed {d g z s e r back tag : Completion} {V : Completion → Prop}
    (h : concrete.FoldRules V d g z s e r) (a : concrete.FreeData V d g z s e back tag) :
    ((presentation d g z s).byFolds r).Closed V := by
  let b := presentation d g z s
  have eq : b.isNum b.i = d := b.right d
  apply FoldRules.closed (e := e) (back := back) (tag := tag)
  · rw [eq]
    exact present_rules h
  rw [eq]
  exact ⟨a.isolated, a.seed, a.next, a.covered, a.inverse, a.left_tag, a.right_tag⟩

namespace Enumerated

/-- Enumerate the orbit of the seed. The same program is used for the
carrier, guard and coverage comparison. -/
def language (z s r : Completion) :=
  (presentation (member (orbit z s)) (guard (orbit z s)) z s).byFolds r

variable {z s r : Completion}

/-- Soundness for every selectable orbit with a fold program and two
observers distinguishing the constructors. No cast or test is assumed. -/
theorem model (hs : Selectable (fun x => ∃ n, run z s n = x)) (hr : IsFold z s r)
    {back tag : Completion} (hb : comp back s = concrete.i)
    (hl : app tag z = concrete.bot) (ht : comp tag s = app concrete.k concrete.top) :
    (language z s r).Closed Valid := by
  let D := fun x => ∃ n, run z s n = x
  have hz : D z := ⟨0, rfl⟩
  have hn : ∀ x, D x → D (app s x) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  have he := orbit_enumerates z s
  have hd := member_decodes he hs
  have hg := guard_exact he hs
  apply presented_closed (back := back) (tag := tag)
    (FoldRules.sound hd hg hs.isolated hz hn hr)
  exact ⟨(unequal_iff_isolated hd).mpr hs.isolated, (valid_at_value hd _).mpr hz,
    (valid_unaryOn hd _).mpr hn, (covers_iff_subset hg hs.isolated he (fun _ => id)).mpr
      (fun _ => id), hb, hl, ht⟩

local notation "K" => embed (Algebra.denote Term.k)
local notation "R" => embed (Algebra.denote Term.inr)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "TOP" => embed (Top.top : Behavior)

open ScottFold (program observe)

/-- The Scott orbit is selectable. This use of the host natural numbers
certifies a family of separators and contributes no symbol to the language. -/
theorem selectable : Selectable (fun x => ∃ n, run K R n = x) := by
  have e (n : ℕ) : run K R n = embed (DiscreteTestable.nat.encode n) := by
    change run K R n = embed (TestingLogic.Testable.numeral n)
    rw [Reach.numeral_eq]
    induction n with
    | zero => rfl
    | succ n ih => rw [run, ih, app_embed]; rfl
  have eq : (fun x => ∃ n, run K R n = x) =
      (fun x => ∃ n, x = embed (DiscreteTestable.nat.encode n)) := by
    funext x
    apply propext
    exact exists_congr fun n => by rw [e, eq_comm]
  rw [eq]
  exact selectable_of_discrete _

theorem checked : (language K R program).Closed Valid :=
  model selectable ScottFold.isFold (back := observe I) (tag := observe TOP)
    (ext_app fun x => by rw [comp_apply, ScottFold.observe_right]; rfl) (ScottFold.observe_left _)
    (ext_app fun x => by
      change app (comp (observe TOP) R) x = app (app K TOP) x
      rw [comp_apply, ScottFold.observe_right, top_apply, k_apply])

/-- Derivability in the new presentation follows from its own rules and
ground certificates, independently of the semantic interpretation. -/
theorem translation {V : Completion → Prop} {back tag : Completion}
    (h : concrete.FoldRules V (member (orbit z s)) (guard (orbit z s)) z s (orbit z s) r)
    (a : concrete.FreeData V (member (orbit z s)) (guard (orbit z s)) z s (orbit z s) back tag)
    {q : Power.Pred []} (proof : Power.Deriv .full q) :
    V (transPred (language z s r) q) :=
  Power.shallow_translation (presented_closed h a) proof

/-- Any proved universal equation exports to the selector guard. -/
theorem export_eq {x y : Power.Term [.num] .num}
    (proof : Power.Deriv .full (.all .num (.eq x y))) :
    app (guard (orbit K R)) (prog (language K R program) x) =
      app (guard (orbit K R)) (prog (language K R program) y) := by
  obtain ⟨h, k⟩ := Power.shallow_export_eq checked proof
  exact le_antisymm h k

end Enumerated
end Hstar.Observation.Completion.Shallow
