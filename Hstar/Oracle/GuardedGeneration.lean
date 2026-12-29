module

public import Hstar.Oracle.DiscreteComprehension
public import Hstar.Oracle.ChurchSearch
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # Induction from one comparison of programs

An order guard restricts program comparison to a carrier. Compare the box of
each input with a single enumeration. On isolated data this checks coverage
exactly. For one seed and one constructor Scott closure computes the enumeration.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion

local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "V" => embed (Algebra.denote Term.closure)

/-- The only obligation for a guard is comparison on the specified domain. -/
def Guards (D : Completion → Prop) (g : Completion) : Prop :=
  ∀ p q, app g p ≤ app g q ↔ ∀ x, D x → app p x ≤ app q x

theorem Classifies.guards {α : Type} {T : TestingLogic.Testable α}
    {P : α → Prop} {d : Completion} (h : Classifies T P d) :
    Guards (fun x => ∃ a, P a ∧ x = embed (T.encode a)) (guardOp T.cast d) := by
  intro p q
  rw [h.guard_le_iff]
  exact ⟨by rintro hp _ ⟨a, ha, rfl⟩; exact hp a ha, fun hp a ha => hp _ ⟨a, ha, rfl⟩⟩

namespace Generation

/-- The continuation returning the result of its argument on a single value. -/
def box := app C I

theorem box_at (x f : Completion) : app (app box x) f = app f x := by
  rw [box, tran_apply, identity_apply]

/-- An enumeration supplies a common upper bound for all the boxed points. -/
def Covers (g e : Completion) := app g box ≤ app g (app K e)

/-- Each callback sees a join of its individual results. -/
def Enumerates (E : Completion → Prop) (e : Completion) :=
  ∀ p, app e p = ⨆ x : {x // E x}, app p x.val

variable {D E : Completion → Prop} {g e z s : Completion}

theorem covers_iff (hg : Guards D g) :
    Covers g e ↔ ∀ x, D x → ∀ p, app p x ≤ app e p := by
  rw [Covers, hg]
  simp only [k_apply]
  constructor
  · intro h x hx p
    rw [← box_at]
    exact app_mono (h x hx) le_rfl
  intro h x hx
  apply le_of_app_le
  intro p
  rw [box_at]
  exact h x hx p

/-- Relative discreteness lets one refute coverage with a single missing point. -/
theorem covers_iff_subset (hg : Guards D g) (hd : Isolated D) (he : Enumerates E e)
    (sub : ∀ x, E x → D x) : Covers g e ↔ ∀ x, D x → E x := by
  rw [covers_iff hg]
  constructor
  · intro h x hx
    by_contra hn
    obtain ⟨p, hp⟩ := hd x hx
    have le := h x hx (embed p)
    rw [he] at le
    refine (hp x hx).mp (le_antisymm (le.trans (iSup_le fun i => ?_)) (embed_bot_le _)) rfl
    exact ((hp _ (sub _ i.property)).mpr (fun eq => hn (eq ▸ i.property))).le
  intro h x hx p
  rw [he]
  exact le_iSup (fun i : {i // E i} => app p i.val) ⟨x, h x hx⟩

/-- Start at a value and repeatedly apply an arbitrary completed program. -/
def run (z s : Completion) : ℕ → Completion
  | 0 => z
  | n + 1 => app s (run z s n)

/-- Apply the Scott closure of precomposition to the callback, then evaluate at the seed. -/
def orbit (z s : Completion) := comp (app box z) (app V (Orbit.shift s))

theorem orbit_at (p : Completion) : app (orbit z s) p = ⨆ n, app p (run z s n) := by
  rw [orbit, comp_apply, box_at]
  exact Orbit.search_at s p (run z s) fun _ => rfl

theorem orbit_enumerates (z s : Completion) :
    Enumerates (fun x => ∃ n, run z s n = x) (orbit z s) := by
  intro p
  rw [orbit_at]
  refine le_antisymm (iSup_le fun n => le_iSup_of_le ⟨_, n, rfl⟩ le_rfl) (iSup_le fun i => ?_)
  obtain ⟨n, hn⟩ := i.property
  rw [← hn]
  exact le_iSup (fun m => app p (run z s m)) n

theorem run_mem (hz : D z) (hs : ∀ x, D x → D (app s x)) (n : ℕ) : D (run z s n) := by
  induction n with
  | zero => exact hz
  | succ n ih => exact hs _ ih

/-- No injectivity or disjointness is needed for induction. Cycles are allowed. -/
theorem covers_iff_induction (hg : Guards D g) (hd : Isolated D)
    (hz : D z) (hs : ∀ x, D x → D (app s x)) :
    Covers g (orbit z s) ↔
      ∀ P : Completion → Prop, P z → (∀ x, D x → P x → P (app s x)) → ∀ x, D x → P x := by
  rw [covers_iff_subset hg hd (orbit_enumerates z s)
    (by rintro _ ⟨n, rfl⟩; exact run_mem hz hs n)]
  constructor
  · intro h P h0 hstep x hx
    obtain ⟨n, rfl⟩ := h x hx
    induction n with
    | zero => exact h0
    | succ n ih => exact hstep _ (run_mem hz hs n) (ih (run_mem hz hs n))
  intro h
  refine h _ ⟨0, rfl⟩ ?_
  rintro _ _ ⟨n, rfl⟩
  exact ⟨n + 1, rfl⟩

/-- Even without isolation, coverage suffices for every zero-set induction. -/
theorem kernel_induction (hg : Guards D g) (hc : Covers g (orbit z s))
    (hz : D z) (hs : ∀ x, D x → D (app s x)) (p : Completion) (h0 : app p z = BOT)
    (step : ∀ x, D x → app p x = BOT → app p (app s x) = BOT) :
    ∀ x, D x → app p x = BOT := by
  intro x hx
  have le := (covers_iff hg).mp hc x hx p
  rw [orbit_at] at le
  refine le_antisymm (le.trans (iSup_le fun n => ?_)) (embed_bot_le _)
  induction n with
  | zero => exact h0.le
  | succ n ih => exact (step _ (run_mem hz hs n) (le_antisymm ih (embed_bot_le _))).le

/-- The singleton greatest value covers everything in box order.
Equality with the seed is nevertheless not inductive evidence for all values. -/
theorem coverage_without_induction :
    Guards (fun _ => True) I ∧ Covers I (orbit TOP I) ∧
      ¬ (∀ P : Completion → Prop, P TOP → (∀ x, P x → P (app I x)) → ∀ x, P x) := by
  have h : Guards (fun _ => True) I := by
    intro p q
    rw [identity_apply, identity_apply]
    exact ⟨fun le _ _ => app_mono le le_rfl, fun f => le_of_app_le fun x => f x trivial⟩
  refine ⟨h, (covers_iff h).mpr ?_, fun f => ?_⟩
  · intro x _ p
    rw [orbit_at]
    exact le_iSup_of_le 0 (app_mono le_rfl (le_embed_top x))
  have e := f (· = TOP) rfl (fun x hx => (identity_apply x).trans hx) BOT
  exact Behavior.bot_ne_top (embedding.injective e)

end Generation
end Hstar.Observation.Completion
