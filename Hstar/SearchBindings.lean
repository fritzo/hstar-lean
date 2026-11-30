module

public import Hstar.SearchAdditivity
import Hstar.Pair.Aggregate

/-!
# A decidable sufficient criterion for additive binding sites

`BindingType.any` admits every behavior. `BindingType.hom a b` admits
functions preserving binary joins that send values satisfying `a` to values
satisfying `b`. A function's result contract is separate from its own
additivity, so partial application cannot silently inherit additivity.

`BindingExpr` is lambda-join syntax with domain and result annotations on each
application. Erasure forgets those annotations and uses the existing
`LambdaKappa` compiler. `check` is a total Boolean certificate checker,
not an inference procedure for unannotated programs. Its soundness holds
under every environment satisfying the declared variable contracts,
including repeated variables and values passed through other functions.
The type checker and context-aware additivity test recurse together.
The tested variable needs no contract; only the other variables do.
-/

@[expose] public section

namespace Hstar

open Observation (Behavior)
open Observation.Behavior

inductive BindingType where
  | any
  | hom : BindingType → BindingType → BindingType
  deriving DecidableEq

namespace BindingType

def Holds : BindingType → Behavior → Prop
  | .any, _ => True
  | .hom a b, f => PreservesJoin f ∧ ∀ x, a.Holds x → b.Holds (app f x)

theorem holds_bot (a : BindingType) : a.Holds ⊥ := by
  induction a with
  | any => trivial
  | hom a b _ ih =>
    exact ⟨bot_preservesJoin, fun x _ => by simpa only [bot_apply] using ih⟩

theorem holds_top (a : BindingType) : a.Holds ⊤ := by
  induction a with
  | any => trivial
  | hom a b _ ih =>
    exact ⟨top_preservesJoin, fun x _ => by simpa only [top_apply] using ih⟩

theorem holds_sup (a : BindingType) {f g : Behavior} (hf : a.Holds f) (hg : a.Holds g) :
    a.Holds (f ⊔ g) := by
  induction a generalizing f g with
  | any => trivial
  | hom a b _ ih =>
    refine ⟨?_, ?_⟩
    · intro x y
      rw [sup_app, sup_app, sup_app, hf.1, hg.1]
      exact sup_sup_sup_comm _ _ _ _
    · intro x hx
      rw [sup_app]
      exact ih (hf.2 x hx) (hg.2 x hx)

end BindingType

/-- Additivity of a value alone does not certify its partially applied outputs. -/
theorem additive_binding_needs_result_contract :
    ∃ f x : Behavior, PreservesJoin f ∧ ¬ PreservesJoin (app f x) := by
  refine ⟨Algebra.denote .identity, selfApply, identity_preservesJoin, ?_⟩
  rw [Observation.Behavior.identity_apply]
  exact selfApply_not_preservesJoin

inductive BindingExpr : Nat → Type where
  | var {n : Nat} : Fin n → BindingExpr n
  | raw {n : Nat} : LambdaKappa n → BindingExpr n
  | bot {n : Nat} : BindingExpr n
  | top {n : Nat} : BindingExpr n
  | join {n : Nat} : BindingExpr n → BindingExpr n → BindingExpr n
  | app {n : Nat} : BindingType → BindingType → BindingExpr n → BindingExpr n → BindingExpr n
  | lam {n : Nat} : BindingExpr (n + 1) → BindingExpr n
  | kon {n : Nat} : BindingExpr n → BindingExpr n

namespace BindingExpr

def erase {n : Nat} : BindingExpr n → LambdaKappa n
  | .var v => .var v
  | .raw t => t
  | .bot => .bot
  | .top => .top
  | .join a b => .join a.erase b.erase
  | .app _ _ f x => .app f.erase x.erase
  | .lam b => .lam b.erase
  | .kon b => .kon b.erase

mutual
  def check {n : Nat} (Γ : Fin n → BindingType) (t : BindingExpr n) : BindingType → Bool
    | .any => true
    | .hom a b => match t with
      | .var v => decide (Γ v = .hom a b)
      | .raw _ => false
      | .bot | .top => true
      | .join f g => f.check Γ (.hom a b) && g.check Γ (.hom a b)
      | .app domain result f x => decide (result = .hom a b) &&
          f.check Γ (.hom domain result) && x.check Γ domain
      | .lam body => body.additiveInΓ (Fin.cases a Γ) 0 && body.check (Fin.cases a Γ) b
      | .kon body => body.check Γ b

  def additiveInΓ {n : Nat} (Γ : Fin n → BindingType) (hole : Fin n) : BindingExpr n → Bool
    | .var _ | .bot | .top => true
    | .raw t => t.additiveIn hole
    | .app domain result f x =>
        (f.additiveInΓ Γ hole && x.erase.avoids hole) ||
        (f.erase.avoids hole && f.check Γ (.hom domain result) && x.additiveInΓ Γ hole)
    | .join a b => a.additiveInΓ Γ hole && b.additiveInΓ Γ hole
    | .lam body => body.additiveInΓ (Fin.cases .any Γ) hole.succ
    | .kon body => body.additiveInΓ Γ hole
end

private theorem sound_pair {n : Nat} (t : BindingExpr n) :
    (∀ Γ a, t.check Γ a = true → ∀ env : Fin n → Behavior,
      (∀ v, (Γ v).Holds (env v)) → a.Holds (t.erase.denote env)) ∧
    (∀ Γ hole, t.additiveInΓ Γ hole = true → ∀ env env' : Fin n → Behavior,
      (∀ v, v ≠ hole → (Γ v).Holds (env v)) →
      (∀ v, v ≠ hole → env v = env' v) →
      t.erase.denote (fun v => env v ⊔ env' v) = t.erase.denote env ⊔ t.erase.denote env') := by
  induction t with
  | var v =>
    constructor
    · intro Γ a h env he
      cases a with
      | any => trivial
      | hom a b => exact (of_decide_eq_true h : Γ v = .hom a b) ▸ he v
    · intro Γ hole h env env' he heq
      rfl
  | raw t =>
    constructor
    · intro Γ a h env he
      cases a with
      | any => trivial
      | hom a b => cases h
    · intro Γ hole h env env' he heq
      exact t.denote_sup_of_additiveIn hole h env env' heq
  | bot =>
    exact ⟨fun Γ a _ env _ => by
      simpa only [erase, LambdaKappa.denote, LambdaKappa.toExpr, Algebra.eval, denote_bottom]
        using a.holds_bot,
      fun _ _ _ _ _ _ _ => (sup_idem _).symm⟩
  | top =>
    exact ⟨fun Γ a _ env _ => by
      simpa only [erase, LambdaKappa.denote, LambdaKappa.toExpr, Algebra.eval, denote_top]
        using a.holds_top,
      fun _ _ _ _ _ _ _ => (sup_idem _).symm⟩
  | join f g hf hg =>
    constructor
    · intro Γ a h env he
      cases a with
      | any => trivial
      | hom a b =>
        obtain ⟨hfa, hga⟩ := Bool.and_eq_true_iff.mp h
        rw [erase, LambdaKappa.denote_join]
        exact BindingType.holds_sup _ (hf.1 Γ _ hfa env he) (hg.1 Γ _ hga env he)
    · intro Γ hole h env env' he heq
      obtain ⟨hfa, hga⟩ := Bool.and_eq_true_iff.mp h
      simp only [erase, LambdaKappa.denote_join]
      rw [hf.2 Γ hole hfa env env' he heq, hg.2 Γ hole hga env env' he heq]
      exact sup_sup_sup_comm _ _ _ _
  | app domain result f x hf hx =>
    constructor
    · intro Γ a h env he
      cases a with
      | any => trivial
      | hom a b =>
        obtain ⟨hff, hxa⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨hr, hfa⟩ := Bool.and_eq_true_iff.mp hff
        have hr' : result = .hom a b := of_decide_eq_true hr
        exact hr' ▸ (hf.1 Γ _ hfa env he).2 _ (hx.1 Γ domain hxa env he)
    · intro Γ hole h env env' he heq
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨hfa, hxa⟩ := Bool.and_eq_true_iff.mp h
        have hxx := x.erase.denote_eq_of_avoids hole hxa env env' heq
        have hxx' := x.erase.denote_eq_of_avoids hole hxa (fun j => env j ⊔ env' j) env
          (fun j hj => by rw [← heq j hj, sup_idem])
        change Observation.Behavior.app (f.erase.denote _) (x.erase.denote _) = _
        rw [hf.2 Γ hole hfa env env' he heq, hxx', sup_app]
        change _ = Observation.Behavior.app (f.erase.denote env) (x.erase.denote env) ⊔
          Observation.Behavior.app (f.erase.denote env') (x.erase.denote env')
        rw [hxx]
      · obtain ⟨hff, hxa⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨hfa, hfc⟩ := Bool.and_eq_true_iff.mp hff
        let envTop := fun j => if j = hole then (⊤ : Behavior) else env j
        have henvTop : ∀ j, (Γ j).Holds (envTop j) := by
          intro j
          by_cases hj : j = hole
          · simpa only [envTop, ite_eq_left hj] using (Γ j).holds_top
          · simpa only [envTop, ite_eq_right hj] using he j hj
        have htop := f.erase.denote_eq_of_avoids hole hfa envTop env
          (fun j hj => by simp only [envTop, ite_eq_right hj])
        have hpres := (hf.1 Γ _ hfc envTop henvTop).1
        rw [htop] at hpres
        have hff' := f.erase.denote_eq_of_avoids hole hfa env env' heq
        have hff'' := f.erase.denote_eq_of_avoids hole hfa (fun j => env j ⊔ env' j) env
          (fun j hj => by rw [← heq j hj, sup_idem])
        change Observation.Behavior.app (f.erase.denote _) (x.erase.denote _) = _
        rw [hff'', hx.2 Γ hole hxa env env' he heq, hpres]
        change _ = Observation.Behavior.app (f.erase.denote env) (x.erase.denote env) ⊔
          Observation.Behavior.app (f.erase.denote env') (x.erase.denote env')
        rw [hff']
  | lam body ih =>
    constructor
    · intro Γ a h env he
      cases a with
      | any => trivial
      | hom a b =>
        obtain ⟨hadd, hbody⟩ := Bool.and_eq_true_iff.mp h
        refine ⟨?_, ?_⟩
        · intro x y
          simp only [erase, LambdaKappa.denote_lam_apply]
          have hh := ih.2 (Fin.cases a Γ) 0 hadd (Fin.cases x env) (Fin.cases y env)
            (fun j => Fin.cases (fun hj => False.elim (hj rfl)) (fun k _ => he k) j)
            (fun j => Fin.cases (fun hj => False.elim (hj rfl)) (fun _ _ => rfl) j)
          have hext : (fun j => Fin.cases x env j ⊔ Fin.cases y env j) =
              Fin.cases (x ⊔ y) env := by
            funext j
            exact Fin.cases rfl (fun _ => sup_idem _) j
          rw [hext] at hh
          exact hh
        · intro x hx
          rw [erase, LambdaKappa.denote_lam_apply]
          exact ih.1 (Fin.cases a Γ) b hbody (Fin.cases x env)
            (fun v => Fin.cases hx (fun i => he i) v)
    · intro Γ hole h env env' he heq
      apply Observation.Behavior.ext
      intro x
      simp only [erase, LambdaKappa.denote_lam_apply, sup_app]
      have hlift : (fun j => Fin.cases x env j ⊔ Fin.cases x env' j) =
          Fin.cases x (fun j => env j ⊔ env' j) := by
        funext j
        exact Fin.cases (sup_idem _) (fun _ => rfl) j
      rw [← hlift]
      change body.additiveInΓ (Fin.cases BindingType.any Γ) hole.succ = true at h
      apply ih.2 (Fin.cases BindingType.any Γ) hole.succ h (Fin.cases x env) (Fin.cases x env')
      · intro j
        exact Fin.cases (fun _ => trivial) (fun k hk => he k (by simpa using hk)) j
      · intro j
        exact Fin.cases (fun _ => rfl) (fun k hk => heq k (by simpa using hk)) j
  | kon body ih =>
    constructor
    · intro Γ a h env he
      cases a with
      | any => trivial
      | hom a b =>
        refine ⟨LambdaKappa.preservesJoin_of_additive (.kon body.erase) rfl env, ?_⟩
        intro x _
        rw [erase, LambdaKappa.denote_kon_apply]
        exact ih.1 Γ b h env he
    · intro Γ hole h env env' he heq
      apply Observation.Behavior.ext
      intro x
      simp only [erase, LambdaKappa.denote_kon_apply, sup_app]
      exact ih.2 Γ hole h env env' he heq

theorem check_sound {n : Nat} (t : BindingExpr n) (Γ : Fin n → BindingType)
    (a : BindingType) (h : t.check Γ a = true) (env : Fin n → Behavior)
    (he : ∀ v, (Γ v).Holds (env v)) : a.Holds (t.erase.denote env) :=
  (sound_pair t).1 Γ a h env he

/-- No contract is required of the tested variable itself. Hole-free
functions can be checked with that variable set to TOP, which satisfies
every contract, without changing their denotation. -/
theorem denote_sup_of_additiveInΓ {n : Nat} (t : BindingExpr n)
    (Γ : Fin n → BindingType) (hole : Fin n) (h : t.additiveInΓ Γ hole = true)
    (env env' : Fin n → Behavior) (he : ∀ v, v ≠ hole → (Γ v).Holds (env v))
    (heq : ∀ v, v ≠ hole → env v = env' v) :
    t.erase.denote (fun v => env v ⊔ env' v) = t.erase.denote env ⊔ t.erase.denote env' :=
  (sound_pair t).2 Γ hole h env env' he heq

/-- The declared result contract, rather than the function's own
additivity alone, guarantees additivity of a value passed through a call. -/
theorem checked_result_preservesJoin {n : Nat} (t : BindingExpr n)
    (Γ : Fin n → BindingType) (a b : BindingType)
    (h : t.check Γ (.hom a b) = true) (env : Fin n → Behavior)
    (he : ∀ v, (Γ v).Holds (env v)) : PreservesJoin (t.erase.denote env) :=
  (t.check_sound Γ (.hom a b) h env he).1

theorem checked_variable_argument_sup {n : Nat} (Γ : Fin n → BindingType)
    (env : Fin n → Behavior) (he : ∀ v, (Γ v).Holds (env v))
    (v : Fin n) (a b : BindingType) (hv : Γ v = .hom a b) (x y : Behavior) :
    Observation.Behavior.app (env v) (x ⊔ y) =
      Observation.Behavior.app (env v) x ⊔ Observation.Behavior.app (env v) y := by
  have hh := he v
  rw [hv] at hh
  exact hh.1 x y

/-- A direct binding site, with arbitrary copies in its checked body.
The context-aware test separately certifies additivity of the lambda itself. -/
theorem check_bind {n : Nat} (Γ : Fin n → BindingType) (domain result : BindingType)
    (body : BindingExpr (n + 1)) (rhs : BindingExpr n)
    (hbody : body.check (Fin.cases domain Γ) result = true)
    (hrhs : rhs.check Γ domain = true) (hadd : body.additiveInΓ (Fin.cases domain Γ) 0 = true) :
    (app domain result (.lam body) rhs).check Γ result = true := by
  cases result with
  | any => rfl
  | hom a b =>
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨by simp, Bool.and_eq_true_iff.mpr ⟨hadd, hbody⟩⟩, hrhs⟩

/-- The two-argument first selector, with a contract at both argument positions. -/
def selectorType : BindingType := .hom .any (.hom .any .any)

/-- A selector passes through identity, is bound, and is copied into both join parts. -/
def copiedSelector : BindingExpr 0 :=
  .app selectorType selectorType (.lam (.join (.var 0) (.var 0)))
    (.app selectorType selectorType (.lam (.var 0)) (.lam (.lam (.var 1))))

theorem copiedSelector_checked : copiedSelector.check Fin.elim0 selectorType = true := by decide

theorem copiedSelector_contract :
    selectorType.Holds (copiedSelector.erase.denote Fin.elim0) :=
  copiedSelector.check_sound Fin.elim0 selectorType copiedSelector_checked Fin.elim0
    (fun v => Fin.elim0 v)

end BindingExpr
end Hstar
