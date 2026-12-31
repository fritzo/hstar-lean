module

public import Hstar.Oracle.DependentSyntax
public import Hstar.Oracle.FamilyFormation
public import Hstar.Oracle.FamilyObserver
public import Hstar.Oracle.FamilySum
public import Hstar.Oracle.FamilyUnit

/-! # Translation of explicit substitutions and dependent judgments -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Translation
open DependentSyntax
open Family
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "U" => Finite.unc

def term : DependentSyntax.Expr → Term
  | .newest => first
  | .drop => second
  | .ident => I
  | .sub t v => term t ◆ term v
  | .lam t => U ▹ term t
  | .app t v => pointwise (term t) (term v)
  | .pair t v => push (term t) (term v)
  | .fst t => first ◆ term t
  | .snd t => second ◆ term t
  | .universeCode => K ▹ Observer.universeKey
  | .star => K ▹ I

mutual
def family : SortExpr → Ty
  | .unit => one
  | .el r => Observer.el (term r)
  | .pi a c => pi (family a) (family c)
  | .sigma a c => sigma (family a) (family c)
  | .sub a t => reindex (family a) (term t)
  | .prf p => prop (statement p)
def statement : Proposition → Ty
  | .equal a t v => Family.eq (family a) (term t) (term v)
  | .all a p => all (family a) (statement p)
  | .sub p t => (statement p).pull (term t)
end

def env : Telescope → Ty
  | [] => Ty.any
  | a :: g => Family.extend (env g) (family a)

def Equivalent (s : Bundle) (g a c : Ty) :=
  ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s → ∀ e, Rel o g e e →
    ∀ x y, At o a e x y ↔ At o c e x y

def Read (s : Bundle) : Judgment → Prop
  | .context g => Family.Context s (env g)
  | .forms g a => Well s (env g) (family a)
  | .states g p => Stable s (env g) (statement p)
  | .maps g h t => Sub s (env g) (env h) (term t) (term t)
  | .conv g a c => Equivalent s (env g) (family a) (family c)
  | .eq g a t v => Related s (env g) (family a) (term t) (term v)
  | .proves g p => Valid s (env g) (statement p)

open Formation (r t)

def equivalence (g a c : Ty) : Form 0 :=
  .all (.all (.all ((r g 0 0).imp ((t a 0 1 2).iff (t c 0 1 2)))))

def target : Judgment → Claim
  | .context g => claim (Formation.ctx (env g))
  | .forms g a => claim (Formation.check (env g) (family a))
  | .states g p => claim (Formation.invariant (env g) (statement p))
  | .maps g h v => (Ty.paired.both (env g)).sub
      ((env h).pull (push (term v ◆ first) (term v ◆ second)))
  | .conv g a c => claim (equivalence (env g) (family a) (family c))
  | .eq g a v w => (Ty.paired.both (env g)).sub ((family a).pull (outputs (term v) (term w)))
  | .proves g p => (diagonal (env g)).sub (statement p)

end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
