module

public import Hstar.WideMasks
import Hstar.BohmStrictness

/-!
# Projection cuts of ignored argument prefixes

A projection cannot recover an ignored argument. After k ignored inputs,
only its k-times residual codomain acts on the remaining value. This gives
an effective rank-zero head rule whose discarded inputs need not already
have normal forms, as required by the adaptive-mask certificate argument.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)

namespace Bohm

def ignore {n : Nat} : Nat → Bohm n → Bohm n
  | 0, t => t
  | k + 1, t => .kon (ignore k t)

theorem denote_ignore_prefix {n : Nat} (k : Nat) (t : Bohm n) (xs : List Behavior)
    (h : xs.length ≤ k) (env : Fin n → Behavior) :
    Observation.Behavior.applyList ((ignore k t).denote env) xs =
      (ignore (k - xs.length) t).denote env := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => simp only [List.length_cons] at h; omega
    | succ k =>
      change Observation.Behavior.applyList
        (Observation.Behavior.app ((Bohm.kon (ignore k t)).denote env) x) xs = _
      rw [denote_kon_apply]
      simpa only [List.length_cons, Nat.add_sub_add_right] using
        ih k (by simpa only [List.length_cons, Nat.add_le_add_iff_right] using h)

end Bohm

/-- Residual after consuming ignored arguments; domains are never used. -/
def EtaProjection.drop : EtaProjection → Nat → EtaProjection
  | p, 0 => p
  | .bot, _ + 1 => .bot
  | .identity, _ + 1 => .identity
  | .join a b, k + 1 => .join (a.drop (k + 1)) (b.drop (k + 1))
  | .arrow _ b, k + 1 => b.drop k

theorem EtaProjection.drop_ignore {n : Nat} (p : EtaProjection) (k : Nat)
    (t : Bohm n) (xs : List Behavior) (h : xs.length ≤ k) (env : Fin n → Behavior) :
    Observation.Behavior.applyList
      (Observation.Behavior.app p.denote ((Bohm.ignore k t).denote env)) xs =
      Observation.Behavior.app (p.drop xs.length).denote
        ((Bohm.ignore (k - xs.length) t).denote env) := by
  induction p generalizing k xs with
  | bot =>
    cases xs <;> simp only [List.length_nil, List.length_cons, drop, EtaProjection.denote, Observation.Behavior.bot_apply,
      Observation.Behavior.applyList_bot]
  | identity =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons, drop, EtaProjection.denote, Observation.Behavior.identity_apply]
      exact Bohm.denote_ignore_prefix k t _ h env
  | join a b ha hb =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons, drop, EtaProjection.denote,
        Observation.Behavior.sup_app, Observation.Behavior.applyList_sup]
      exact congrArg₂ (· ⊔ ·) (ha k _ h) (hb k _ h)
  | arrow a b _ hb =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases k with
      | zero => simp only [List.length_cons] at h; omega
      | succ k =>
        change Observation.Behavior.applyList
          (Observation.Behavior.app
            (Observation.Behavior.app (Observation.Behavior.projectionArrow a.denote b.denote)
              ((Bohm.kon (Bohm.ignore k t)).denote env)) x) xs = _
        rw [Observation.Behavior.projectionArrow_apply, Bohm.denote_kon_apply]
        simpa only [List.length_cons, drop, Nat.add_sub_add_right] using
          hb k xs (by simpa only [List.length_cons, Nat.add_le_add_iff_right] using h)

theorem botMask_eq_ignore_normal {n : Nat} (k : Nat) (f : Behavior) (t : Bohm n)
    (env : Fin n → Behavior)
    (h : t.denote env = Observation.Behavior.applyList f (List.replicate k ⊥)) :
    Observation.Behavior.app (EtaProjection.botMask k).denote f = (Bohm.ignore k t).denote env := by
  apply Observation.Behavior.eq_of_applyList_ofFn k
  intro args
  rw [EtaProjection.denote_botMask, Observation.Behavior.constantMaskPair_section_spine k _ _
    (List.length_ofFn), Bohm.denote_ignore_prefix k t _ (by simp)]
  simpa only [List.length_ofFn, Nat.sub_self, Bohm.ignore] using h.symm

/-- After the full ignored prefix, the residual projection acts directly
on the BOT probe, even when that probe has no known normal form. -/
theorem EtaProjection.drop_botMask (p : EtaProjection) (f : Behavior) (xs : List Behavior) :
    Observation.Behavior.applyList
      (Observation.Behavior.app p.denote
        (Observation.Behavior.app (EtaProjection.botMask xs.length).denote f)) xs =
      Observation.Behavior.app (p.drop xs.length).denote
        (Observation.Behavior.applyList f (List.replicate xs.length ⊥)) := by
  let t : Bohm 1 := .head 0 .nil
  let env : Fin 1 → Behavior := fun _ =>
    Observation.Behavior.applyList f (List.replicate xs.length ⊥)
  have ht : t.denote env = Observation.Behavior.applyList f (List.replicate xs.length ⊥) :=
    Bohm.denote_head_values env 0 .nil
  rw [botMask_eq_ignore_normal xs.length f t env ht, p.drop_ignore xs.length t xs le_rfl env]
  simpa only [Nat.sub_self, Bohm.ignore] using congrArg (Observation.Behavior.app
    (p.drop xs.length).denote) ht

/-- No syntax or normalization is required for the discarded arguments. -/
def ignoredPrefixNormal {n : Nat} (p : EtaProjection) (k count : Nat) (t : Bohm n) : Bohm n :=
  (p.drop count).normalizer.cut (Bohm.ignore (k - count) t)

theorem denote_ignoredPrefixNormal {n : Nat} (p : EtaProjection) (k : Nat) (t : Bohm n)
    (xs : List Behavior) (h : xs.length ≤ k) (env : Fin n → Behavior) :
    (ignoredPrefixNormal p k xs.length t).denote env =
      Observation.Behavior.applyList
        (Observation.Behavior.app p.denote ((Bohm.ignore k t).denote env)) xs := by
  rw [ignoredPrefixNormal, (p.drop xs.length).normalizer.cut_correct]
  exact (p.drop_ignore k t xs h env).symm

end Hstar
