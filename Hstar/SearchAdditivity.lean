module

public import Hstar.RuntimeAdditivity
public import Hstar.Semi.Join

/-!
# The local lambda-join additivity test

`additive` certifies preservation of binary joins in a function's argument.
`additiveIn` certifies the same equation for one free variable. The two
tests recurse together: an argument occurrence is allowed only when the
function is hole-free and itself passes `additive`. Joins may contain the
variable in both parts; hole-free expressions are allowed everywhere.

`LambdaKappa` is the existing scoped lambda-join source syntax: `lam` binds
a variable, and `kon` forms a constant function. Its interpretation uses
the verified finite S/K/J compiler. This proves a source-language semantic
contract, without asserting correspondence with a C++ implementation.
-/

@[expose] public section

namespace Hstar.LambdaKappa

open Observation (Behavior)
open Observation.Behavior

mutual
  def additive {n : Nat} : LambdaKappa n → Bool
    | .bot | .top | .kon _ => true
    | .lam body => body.additiveIn 0
    | .join a b => a.additive && b.additive
    | .var _ | .app _ _ => false

  def additiveIn {n : Nat} (hole : Fin n) : LambdaKappa n → Bool
    | .var _ | .bot | .top => true
    | .app f x => (f.additiveIn hole && x.avoids hole) ||
        (f.avoids hole && f.additive && x.additiveIn hole)
    | .join a b => a.additiveIn hole && b.additiveIn hole
    | .lam body => body.additiveIn hole.succ
    | .kon body => body.additiveIn hole
end

private theorem additive_sound_pair {n : Nat} (t : LambdaKappa n) :
    (t.additive = true → ∀ env, PreservesJoin (t.denote env)) ∧
    (∀ hole, t.additiveIn hole = true → ∀ env env' : Fin n → Behavior,
      (∀ j, j ≠ hole → env j = env' j) →
      t.denote (fun j => env j ⊔ env' j) = t.denote env ⊔ t.denote env') := by
  induction t with
  | var v => exact ⟨by simp [additive], fun _ _ _ _ _ => rfl⟩
  | bot =>
    exact ⟨fun _ _ => by simpa only [denote, toExpr, Algebra.eval, denote_bottom] using
      bot_preservesJoin, fun _ _ _ _ _ => (sup_idem _).symm⟩
  | top =>
    exact ⟨fun _ _ => by simpa only [denote, toExpr, Algebra.eval, denote_top] using
      top_preservesJoin, fun _ _ _ _ _ => (sup_idem _).symm⟩
  | app f x hf hx =>
    refine ⟨by simp [additive], ?_⟩
    intro hole h env env' he
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨hfa, hxa⟩ := Bool.and_eq_true_iff.mp h
      have hxx := x.denote_eq_of_avoids hole hxa env env' he
      have hxx' := x.denote_eq_of_avoids hole hxa (fun j => env j ⊔ env' j) env
        (fun j hj => by rw [← he j hj, sup_idem])
      change Observation.Behavior.app (f.denote _) (x.denote _) = _
      rw [hf.2 hole hfa env env' he, hxx', sup_app]
      change _ = Observation.Behavior.app (f.denote env) (x.denote env) ⊔ Observation.Behavior.app (f.denote env') (x.denote env')
      rw [hxx]
    · obtain ⟨hff, hxa⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hfa, hfp⟩ := Bool.and_eq_true_iff.mp hff
      have hff' := f.denote_eq_of_avoids hole hfa env env' he
      have hff'' := f.denote_eq_of_avoids hole hfa (fun j => env j ⊔ env' j) env
        (fun j hj => by rw [← he j hj, sup_idem])
      change Observation.Behavior.app (f.denote _) (x.denote _) = _
      rw [hff'', hx.2 hole hxa env env' he, hf.1 hfp env]
      change _ = Observation.Behavior.app (f.denote env) (x.denote env) ⊔ Observation.Behavior.app (f.denote env') (x.denote env')
      rw [hff']
  | join a b ha hb =>
    constructor
    · intro h env x y
      obtain ⟨haa, hba⟩ := Bool.and_eq_true_iff.mp h
      rw [denote_join, sup_app, sup_app, sup_app,
        ha.1 haa env, hb.1 hba env]
      exact sup_sup_sup_comm _ _ _ _
    · intro hole h env env' he
      obtain ⟨haa, hba⟩ := Bool.and_eq_true_iff.mp h
      rw [denote_join, denote_join, denote_join, ha.2 hole haa env env' he,
        hb.2 hole hba env env' he]
      exact sup_sup_sup_comm _ _ _ _
  | lam body ih =>
    constructor
    · intro h env x y
      rw [denote_lam_apply, denote_lam_apply, denote_lam_apply]
      have hh := ih.2 0 h (Fin.cases x env) (Fin.cases y env)
        (fun j => Fin.cases (fun hj => False.elim (hj rfl)) (fun _ _ => rfl) j)
      have he : (fun j => Fin.cases x env j ⊔ Fin.cases y env j) =
          Fin.cases (x ⊔ y) env := by
        funext j
        exact Fin.cases rfl (fun _ => sup_idem _) j
      rw [he] at hh
      exact hh
    · intro hole h env env' he
      apply ext
      intro x
      rw [denote_lam_apply, sup_app, denote_lam_apply, denote_lam_apply]
      have hlift : (fun j => Fin.cases x env j ⊔ Fin.cases x env' j) =
          Fin.cases x (fun j => env j ⊔ env' j) := by
        funext j
        exact Fin.cases (sup_idem _) (fun _ => rfl) j
      rw [← hlift]
      apply ih.2 hole.succ h (Fin.cases x env) (Fin.cases x env')
      intro j
      exact Fin.cases (fun _ => rfl) (fun k hk => he k (by simpa using hk)) j
  | kon body ih =>
    constructor
    · intro _ env x y
      rw [denote_kon_apply, denote_kon_apply, denote_kon_apply, sup_idem]
    · intro hole h env env' he
      apply ext
      intro x
      rw [denote_kon_apply, sup_app, denote_kon_apply, denote_kon_apply]
      exact ih.2 hole h env env' he

theorem preservesJoin_of_additive {n : Nat} (t : LambdaKappa n)
    (h : t.additive = true) (env : Fin n → Behavior) : PreservesJoin (t.denote env) :=
  (additive_sound_pair t).1 h env

theorem denote_sup_of_additiveIn {n : Nat} (t : LambdaKappa n) (hole : Fin n)
    (h : t.additiveIn hole = true) (env env' : Fin n → Behavior)
    (he : ∀ j, j ≠ hole → env j = env' j) :
    t.denote (fun j => env j ⊔ env' j) = t.denote env ⊔ t.denote env' :=
  (additive_sound_pair t).2 hole h env env' he

theorem fill_sup_of_additiveIn (t : LambdaKappa 1) (h : t.additiveIn 0 = true)
    (a b : Behavior) : t.fill (a ⊔ b) = t.fill a ⊔ t.fill b := by
  have hh := t.denote_sup_of_additiveIn 0 h (Fin.cases a Fin.elim0)
    (Fin.cases b Fin.elim0)
    (fun j => Fin.cases (fun hj => False.elim (hj rfl)) (fun i => Fin.elim0 i) j)
  have he : (fun j => Fin.cases a Fin.elim0 j ⊔ Fin.cases b Fin.elim0 j) =
      (Fin.cases (a ⊔ b) Fin.elim0 : Fin 1 → Behavior) := by
    funext j
    exact Fin.cases rfl (fun i => Fin.elim0 i) j
  rw [he] at hh
  exact hh

end Hstar.LambdaKappa
