module

public import Hstar.Oracle.ShallowArithmetic

/-! # A substitution interface for program judgments

The query sort is abstract. The compiler uses only a right action by
programs and equations moving that action through query operations.
Membership defaults to a zero test. Either sort can have a domain guard.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open Power (Base Ctx Var Pred)
open Power.Base
open Shallow

variable {U W : Type} {domain : Option U} {b : Basis U domain}

structure Membership (b : Basis U domain) (pull : W → U → W) where
  test : U → U → W
  action : ∀ x p t, pull (test x p) t = test (b.dot x t) (b.dot p t)

def Membership.zeros (b : Basis U domain) (eq : U → U → W) (pull : W → U → W)
    (h : ∀ f g t, pull (eq f g) t = eq (b.dot f t) (b.dot g t)) : Membership b pull where
  test x p := eq (b.sub p x) (b.ap b.k b.bot)
  action x p t := by rw [h, b.distribute, b.constant]

structure Language (b : Basis U domain) (W : Type) where
  eq : U → U → W
  imp : W → W → W
  meet : W → W → W
  bind : Base → W → W
  pull : W → U → W
  action : ∀ p f g, pull (pull p f) g = pull p (b.dot f g)
  eq_pull : ∀ f g t, pull (eq f g) t = eq (b.dot f t) (b.dot g t)
  imp_pull : ∀ p q t, pull (imp p q) t = imp (pull p t) (pull q t)
  meet_pull : ∀ p q t, pull (meet p q) t = meet (pull p t) (pull q t)
  bind_pull : ∀ s p t, pull (bind s p) t = bind s (pull p (b.lift t))
  membership : Membership b pull := Membership.zeros b eq pull eq_pull

namespace Language
variable (L : Language b W)

def zero (f : U) := L.eq f (b.ap b.k b.bot)
def absurd := L.eq (b.ap b.k b.bot) (b.ap b.k b.top)
def mem (x p : U) := L.membership.test x p
def neg (p : W) := L.imp p L.absurd
def equiv (p q : W) := L.meet (L.imp p q) (L.imp q p)
def someArg (s : Base) (q : W) := L.neg (L.bind s (L.neg q))

theorem mem_pull (x p t : U) :
    L.pull (L.mem x p) t = L.mem (b.dot x t) (b.dot p t) :=
  L.membership.action x p t

theorem absurd_pull (t : U) : L.pull L.absurd t = L.absurd := by
  simp only [absurd, L.eq_pull, b.constant]

/-- The query compares the fresh witness at slot one with the predicate
in the original environment, keeping the datum at slot zero. -/
def collect (q : W) :=
  L.someArg sets (L.bind num (L.equiv (L.mem b.hd (b.dot b.hd b.tl))
    (L.pull q (b.lift b.tl))))

/-- Induction for the zero set of one arbitrary program in the environment. -/
def inductOn (p : U) :=
  L.imp (L.mem b.zeroT p)
    (L.imp (L.bind num (L.imp (L.mem b.hd (b.dot p b.tl))
      (L.mem (b.succT b.hd) (b.dot p b.tl))))
      (L.bind num (L.mem b.hd (b.dot p b.tl))))

def translate : {Γ : Ctx} → Pred Γ → W
  | _, .eq a c => L.eq (transNum b a) (transNum b c)
  | _, .mem a (.var i) => L.mem (transNum b a) (proj b i)
  | _, .mem a (.name p) => L.pull (translate p) (b.plug (transNum b a))
  | _, .bot => L.absurd
  | _, .meet p q => L.meet (translate p) (translate q)
  | _, .imp p q => L.imp (translate p) (translate q)
  | _, .all s p => L.bind s (translate p)

variable {Γ Δ : Ctx}

theorem translate_ren {Γ Δ : Ctx} {r : Power.Ren Γ Δ} {t : U} (hr : MatchesRen b r t) :
    (p : Pred Γ) → L.translate (Power.ren r p) = L.pull (L.translate p) t
  | .eq a c => by simp only [Power.ren, translate, transNum_ren b hr, L.eq_pull]
  | .mem a (.var i) => by simp only [Power.ren, translate, transNum_ren b hr, L.mem_pull, hr i]
  | .mem a (.name p) => by
    simp only [Power.ren, translate, transNum_ren b hr, translate_ren (hr.lift num) p,
      L.action]
    rw [b.lift_plug]
    simp only [Basis.plug, b.push_dot, b.left]
  | .bot => by rw [Power.ren, translate, translate, L.absurd_pull]
  | .meet p q => by
    rw [Power.ren, translate, translate, L.meet_pull, translate_ren hr p, translate_ren hr q]
  | .imp p q => by
    rw [Power.ren, translate, translate, L.imp_pull, translate_ren hr p, translate_ren hr q]
  | .all s p => by
    rw [Power.ren, translate, translate, L.bind_pull, translate_ren (hr.lift s) p]

theorem translate_sub {Γ Δ : Ctx} {σ : Power.Sub Γ Δ} {t : U} (hs : MatchesSub b σ t) :
    (p : Pred Γ) → L.translate (Power.sub σ p) = L.pull (L.translate p) t
  | .eq a c => by simp only [Power.sub, translate, transNum_sub b hs, L.eq_pull]
  | .mem a (.var i) => by
    obtain ⟨j,hj,e⟩ := hs.2 i
    simp only [Power.sub, hj, translate, transNum_sub b hs, L.mem_pull, e]
  | .mem a (.name p) => by
    simp only [Power.sub, translate, transNum_sub b hs, translate_sub (hs.lift num) p,
      L.action]
    rw [b.lift_plug]
    simp only [Basis.plug, b.push_dot, b.left]
  | .bot => by rw [Power.sub, translate, translate, L.absurd_pull]
  | .meet p q => by
    rw [Power.sub, translate, translate, L.meet_pull, translate_sub hs p, translate_sub hs q]
  | .imp p q => by
    rw [Power.sub, translate, translate, L.imp_pull, translate_sub hs p, translate_sub hs q]
  | .all s p => by
    rw [Power.sub, translate, translate, L.bind_pull, translate_sub (hs.lift s) p]

theorem translate_collect (p : Pred (num :: Γ)) :
    L.translate (Power.comprehension p) = L.collect (L.translate p) := by
  simp only [Power.comprehension, Power.someOf, Power.describes, Power.iffOf, Power.neg,
    Power.extn, Power.head, Power.wk, Power.ren, translate, transNum, proj,
    translate_ren L (matchesRen_shift2 b), collect, someArg, neg, equiv, Basis.lift]

theorem translate_induct (i : Var Γ sets) :
    L.translate (Power.inductionLaw (.var i)) = L.inductOn (proj b i) := by
  simp only [Power.inductionLaw, Power.extn, Power.head, Power.wk, Power.ren, translate,
    transNum, proj, inductOn]

end Language
end Hstar.Observation.Completion.Reflection
