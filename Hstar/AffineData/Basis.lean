module

public import Hstar.LambdaKappa.Metadata
import Hstar.CombinatorEquations

/-!
# Affine representatives in the observational quotient

The basis consists of composition B, exchange C, discard K, identity I,
and the observation constants TOP and BOT. The two constants are treated
as atoms, as in the eager reducer. No join or duplicator is primitive here.
-/

@[expose] public section

namespace Hstar.AffineData

open Observation (Behavior)
open Observation.Behavior

local notation "B" => (Algebra.denote Term.b : Behavior)
local notation "C" => (Algebra.denote Term.c : Behavior)
local notation "K" => (Algebra.denote Term.k : Behavior)
local notation "I" => (Algebra.denote Term.identity : Behavior)
local notation "TOP" => (Top.top : Behavior)
local notation "BOT" => (Bot.bot : Behavior)
local infixl:70 " ⬝ " => Behavior.app

/-- The indices count work for the induction and occurrences of the hole.
The functions are denotations, so equality of behaviors already transports witnesses. -/
inductive Built : Nat → Nat → (Behavior → Behavior) → Prop
  | b : Built 2 0 (fun _ => B)
  | c : Built 1 0 (fun _ => C)
  | k : Built 1 0 (fun _ => K)
  | i : Built 1 0 (fun _ => I)
  | top : Built 0 0 (fun _ => TOP)
  | bot : Built 0 0 (fun _ => BOT)
  | hole : Built 0 1 id
  | ap {m n i j f a} : Built m i f → Built n j a →
      Built (m + n + 1) (i + j) (fun x => f x ⬝ a x)

/-- A closed expression in the affine basis denotes this behavior. -/
def Affine (a : Behavior) := ∃ n, Built n 0 (fun _ => a)

theorem Affine.ap {f x : Behavior} (hf : Affine f) (hx : Affine x) : Affine (f ⬝ x) := by
  obtain ⟨_, u⟩ := hf
  obtain ⟨_, v⟩ := hx
  exact ⟨_, u.ap v⟩

theorem affineK : Affine K := ⟨_, .k⟩
theorem affineI : Affine I := ⟨_, .i⟩
theorem affineB : Affine B := ⟨_, .b⟩
theorem affineC : Affine C := ⟨_, .c⟩
theorem affineBot : Affine BOT := ⟨_, .bot⟩
theorem affineTop : Affine TOP := ⟨_, .top⟩

/-! ## Bracket abstraction with occurrence counts -/

open LambdaKappa (IsAffine varCount denote denote_lam_apply)

/-- Open combinator expressions, indexed by the multiplicity of each free
variable and the interpretation in every environment. -/
private inductive Form (n : Nat) : (Fin n → Nat) → ((Fin n → Behavior) → Behavior) → Prop
  | var (v : Fin n) : Form n (fun i => if i = v then 1 else 0) (fun env => env v)
  | const {x} : Affine x → Form n (fun _ => 0) (fun _ => x)
  | ap {a b f g} : Form n a f → Form n b g →
      Form n (fun i => a i + b i) (fun env => f env ⬝ g env)

private theorem Form.drop {n a f} (h : Form (n + 1) a f) (hz : a 0 = 0) :
    ∃ g, Form n (fun i => a i.succ) g ∧ ∀ env x, g env = f (Fin.cases x env) := by
  induction h with
  | var v =>
    cases v using Fin.cases with
    | zero => simp at hz
    | succ v =>
      refine ⟨fun env => env v, ?_, fun env x => ?_⟩
      · simpa using (Form.var v)
      · simp
  | const hx => exact ⟨_, .const hx, fun _ _ => rfl⟩
  | ap _ _ hf hg =>
    dsimp only at hz
    obtain ⟨_, u, hu⟩ := hf (by omega)
    obtain ⟨_, v, hv⟩ := hg (by omega)
    exact ⟨_, .ap u v, fun env x => congrArg₂ app (hu env x) (hv env x)⟩

/-- When only the left subterm uses the input, exchange puts the fixed
argument last. Otherwise composition feeds the input to the right subterm. -/
private theorem Form.abstract {n a f} (h : Form (n + 1) a f) (hz : a 0 ≤ 1) :
    ∃ g, Form n (fun i => a i.succ) g ∧ ∀ env x, g env ⬝ x = f (Fin.cases x env) := by
  induction h with
  | var v =>
    cases v using Fin.cases with
    | zero =>
      refine ⟨fun _ => I, ?_, fun env x => ?_⟩
      · simpa [Fin.succ_ne_zero] using (Form.const (n := n) affineI)
      · exact Observation.Behavior.identity_apply x
    | succ v =>
      refine ⟨fun env => K ⬝ env v, ?_, fun env x => ?_⟩
      · simpa using (Form.ap (.const affineK) (.var v))
      · exact k_apply _ _
  | const hx => exact ⟨_, .const (affineK.ap hx), fun _ _ => k_apply _ _⟩
  | @ap a b f g u v hf hg =>
    dsimp only at hz
    by_cases ha : a 0 = 0
    · obtain ⟨l, hl, el⟩ := u.drop ha
      obtain ⟨r, hr, er⟩ := hg (by omega)
      refine ⟨fun env => B ⬝ l env ⬝ r env, ?_, fun env x => ?_⟩
      · simpa using ((Form.const affineB).ap hl).ap hr
      · exact (b_eval _ _ _).trans (congrArg₂ app (el env x) (er env x))
    · obtain ⟨l, hl, el⟩ := hf (by omega)
      obtain ⟨r, hr, er⟩ := v.drop (by omega)
      refine ⟨fun env => C ⬝ l env ⬝ r env, ?_, fun env x => ?_⟩
      · simpa using ((Form.const affineC).ap hl).ap hr
      · exact (tran_apply _ _ _).trans (congrArg₂ app (el env x) (er env x))

private theorem form_of_isAffine {n} {t : LambdaKappa n} (h : IsAffine t) :
    Form n (fun v => varCount v t) (fun env => denote env t) := by
  induction t with
  | var i => exact .var i
  | @top n =>
    have e : (fun env => denote env (.top : LambdaKappa n)) = fun _ => TOP :=
      funext fun _ => denote_top
    rw [e]
    exact .const affineTop
  | @bot n =>
    have e : (fun env => denote env (.bot : LambdaKappa n)) = fun _ => BOT :=
      funext fun _ => denote_bottom
    rw [e]
    exact .const affineBot
  | join => exact h.elim
  | app f x hf hx => exact .ap (hf h.1) (hx h.2.1)
  | kon t ih =>
    have ht := (Form.const affineK).ap (ih h)
    simp only [Nat.zero_add] at ht
    exact ht
  | lam t ih =>
    obtain ⟨g, hg, he⟩ := (ih h).abstract (IsAffine.varCount_le_one (t := t) h 0)
    have e : (fun env => denote env (.lam t)) = g := by
      funext env
      exact Observation.Behavior.ext fun x => (denote_lam_apply env t x).trans (he env x).symm
    rw [e]
    exact hg

private theorem Form.eval {n a f} (h : Form n a f) (env : Fin n → Behavior)
    (he : ∀ i, Affine (env i)) : Affine (f env) := by
  induction h with
  | var v => exact he v
  | const hx => exact hx
  | ap _ _ hf hg => exact hf.ap hg

/-- Materialization affinity implies affine representability, also after
substituting arbitrary affine behaviors for the free variables. -/
theorem affine_denote {n} {t : LambdaKappa n} (h : IsAffine t) (env : Fin n → Behavior)
    (he : ∀ i, Affine (env i)) : Affine (denote env t) :=
  (form_of_isAffine h).eval env he

private theorem Built.expand {m i f} (h : Built m i f) (hi : i = 0) :
    ∃ t : LambdaKappa 0, IsAffine t ∧ denote Fin.elim0 t = f BOT := by
  induction h with
  | b =>
    refine ⟨.lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0))))),
      (LambdaKappa.isAffine_eq_true _).mp (by decide), ?_⟩
    apply Observation.Behavior.ext
    intro f
    apply Observation.Behavior.ext
    intro g
    apply Observation.Behavior.ext
    intro x
    rw [denote_lam_apply, denote_lam_apply, denote_lam_apply]
    exact (b_eval f g x).symm
  | c =>
    refine ⟨.lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1)))),
      (LambdaKappa.isAffine_eq_true _).mp (by decide), ?_⟩
    apply Observation.Behavior.ext
    intro f
    apply Observation.Behavior.ext
    intro x
    apply Observation.Behavior.ext
    intro y
    rw [denote_lam_apply, denote_lam_apply, denote_lam_apply]
    exact (tran_apply f x y).symm
  | k =>
    refine ⟨.lam (.kon (.var 0)), trivial, ?_⟩
    exact Observation.Behavior.ext fun x => denote_lam_apply _ _ x
  | i => exact ⟨.identity, trivial, LambdaKappa.identity_denote⟩
  | top => exact ⟨.top, trivial, denote_top⟩
  | bot => exact ⟨.bot, trivial, denote_bottom⟩
  | hole => contradiction
  | ap _ _ hf hg =>
    obtain ⟨t, ht, et⟩ := hf (by omega)
    obtain ⟨u, hu, eu⟩ := hg (by omega)
    exact ⟨.app t u, ⟨ht, hu, fun v => Fin.elim0 v⟩, congrArg₂ app et eu⟩

/-- A behavior belongs to the affine basis exactly when some closed spelling
passes the eager reducer's structural affinity check. -/
theorem affine_iff (x : Behavior) :
    Affine x ↔ ∃ t : LambdaKappa 0, IsAffine t ∧ denote Fin.elim0 t = x := by
  constructor
  · rintro ⟨_, h⟩
    exact h.expand rfl
  · rintro ⟨t, ht, rfl⟩
    exact affine_denote ht _ fun v => Fin.elim0 v

end Hstar.AffineData
