module

public import Hstar.Oracle.ChurchPower
import Hstar.Oracle.ChurchReadback
public import Hstar.Oracle.PowerSyntax

/-! # Arithmetic with both sorts interpreted by completed programs

This is a semantics for the existing inclusion calculus. The quantifiers
are logical binders, and the name operation uses a semantic supremum.
-/

@[expose] public noncomputable section
namespace Hstar.Power.Native
open Base Kind
open Observation (Behavior Completion)
open Observation.Completion
open Observation.Completion.Church (atom support)
open SystemF.Certificate (church toChurch fromChurch)
open TestingLogic.Testable (natType natTest)
open PartrecCompiler (num addC mulC)
local notation "I" => embed (Algebra.denote Hstar.Term.identity)
local notation "D" => embed fromChurch
local notation "E" => embed toChurch
local notation "R" => embed (Algebra.denote Hstar.Term.inr)
local notation "N" => embed ChurchNumeral.raw

def number (x : Completion) : Prop :=
  app N x = x ∧ app (embed natType) (app D x) = app D x ∧ app (embed natTest) (app D x) = I

theorem number_iff (x : Completion) : number x ↔ ∃ n, x = atom n := Church.numeral_iff x

def binary (f : Behavior) (a b : Completion) :=
  app E (app (app (embed f) (app D a)) (app D b))

theorem decode_atom (n : ℕ) : app D (atom n) = embed (num n) := by
  rw [atom, app_embed, ChurchNumeral.from_apply]
  exact congrArg embed (SystemF.Certificate.decode n)

theorem atom_inj : Function.Injective atom := by
  intro n m e
  have h := congrArg (Church.probe n) e
  by_contra hn
  rw [Church.probe_atom, Church.probe_atom, ite_eq_left rfl, ite_eq_right hn] at h
  exact Behavior.bot_ne_top (embedding.injective h.symm)

abbrev Value : Kind → Type
  | .obj _ => Completion
  | .prop => Prop

abbrev Assignment (Γ : Ctx) := ∀ {s}, Var Γ s → Completion

variable {Γ : Ctx} {k : Kind} {s : Base}

def cons (σ : Assignment Γ) (v : Completion) : Assignment (s :: Γ)
  | _, .here => v
  | _, .there i => σ i

def quant : Base → (Completion → Prop) → Prop
  | .num, p => ∀ x, number x → p x
  | .sets, p => ∀ x, p x

def denote {Γ : Ctx} {k : Kind} (σ : Assignment Γ) : Expr Γ k → Value k
  | .var i => σ i
  | .zero => atom 0
  | .succ a => app E (app R (app D (denote σ a)))
  | .add a b => binary addC (denote σ a) (denote σ b)
  | .mul a b => binary mulC (denote σ a) (denote σ b)
  | .eq a b => (denote σ a : Completion) = denote σ b
  | .mem a b => (denote σ a : Completion) ≤ denote σ b
  | .bot => False
  | .meet a b => (denote σ a : Prop) ∧ (denote σ b : Prop)
  | .imp a b => (∀ _ : (denote σ a : Prop), (denote σ b : Prop))
  | .all t p => quant t (fun x => denote (cons σ x) p)
  | .name p => Church.name {n | denote (cons σ (atom n)) p}

def Matches : (k : Kind) → Value k → Den k → Prop
  | .obj .num, x, n => x = atom n
  | .obj .sets, x, p => ∀ n, atom n ≤ x ↔ p n
  | .prop, a, b => a ↔ b

def Agrees (σ : Assignment Γ) (ρ : Env Γ) :=
  ∀ {t} (i : Var Γ t), Matches (.obj t) (σ i) (ρ i)

theorem extend {σ : Assignment Γ} {ρ : Env Γ} (h : Agrees σ ρ)
    {x : Completion} {y : Val s} (e : Matches (.obj s) x y) :
    Agrees (cons (s := s) σ x) (push ρ y) := by
  intro t i
  cases i with
  | here => exact e
  | there i => exact h i

theorem faithful (a : Expr Γ k) {σ : Assignment Γ} {ρ : Env Γ} (h : Agrees σ ρ) :
    Matches k (denote σ a) (eval ρ a) := by
  induction a with
  | var i => exact h i
  | zero => rfl
  | succ a ih =>
    have e := ih h
    simp only [Matches] at e
    simp only [Matches, denote, eval, e, decode_atom]
    change app E (app R (embed (num _))) = _
    rw [app_embed]
    change app E (embed (num (_ + 1))) = _
    rw [app_embed, SystemF.Certificate.toChurch_num]
    rfl
  | add a b ha hb =>
    have ea := ha h
    have eb := hb h
    simp only [Matches] at ea eb
    simp only [Matches, denote, eval, ea, eb, binary, decode_atom, app_embed,
      PartrecCompiler.add_num, SystemF.Certificate.toChurch_num]
    rfl
  | mul a b ha hb =>
    have ea := ha h
    have eb := hb h
    simp only [Matches] at ea eb
    simp only [Matches, denote, eval, ea, eb, binary, decode_atom, app_embed,
      PartrecCompiler.mul_num, SystemF.Certificate.toChurch_num]
    rfl
  | eq a b ha hb =>
    have ea := ha h
    have eb := hb h
    simp only [Matches] at ea eb
    simp only [Matches, denote, eval, ea, eb, atom_inj.eq_iff]
  | mem a b ha hb =>
    have ea := ha h
    simp only [Matches] at ea
    simp only [Matches, denote, eval, ea]
    exact hb h _
  | bot => exact Iff.rfl
  | meet a b ha hb => exact and_congr (ha h) (hb h)
  | imp a b ha hb => exact imp_congr (ha h) (hb h)
  | all t p ih =>
    cases t with
    | num =>
      constructor
      · intro hp n
        exact (ih (extend h (s := .num) (x := atom n) (y := n) rfl)).mp
          (hp _ ((number_iff _).mpr ⟨n,rfl⟩))
      intro hp x hx
      obtain ⟨n,rfl⟩ := (number_iff _).mp hx
      exact (ih (extend h (s := .num) (x := atom n) (y := n) rfl)).mpr (hp n)
    | sets =>
      constructor
      · intro hp p
        exact (ih (extend h (s := .sets) (x := Church.name p) (y := p)
          (fun n => Church.member n p))).mp (hp _)
      intro hp x
      exact (ih (extend h (s := .sets) (x := x) (y := support x)
        (fun _ => Iff.rfl))).mpr (hp _)
  | name p ih =>
    intro n
    exact (Church.member n _).trans (ih (extend h (s := .num) (x := atom n) (y := n) rfl))

end Hstar.Power.Native
