module

public import Hstar.Oracle.OmegaCertificate

/-! # A first-order test for the witness of an arithmetic model

The variables in each test range only over programs. Index variables
range over the generated data by one additional guard.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Omega
namespace Check
local notation "Z" => embed (Algebra.denote Term.k)
local notation "N" => embed (Algebra.denote Term.inr)
local notation "BOT" => embed (⊥ : Behavior)

def over (P : Completion → Prop) := ∀ x, number x → P x

def has (p : Completion) (P : Completion → Prop) :=
  ∃ i, number i ∧ ∀ e, inside p e → (lookup p i e ↔ P e)

def atom (p : Completion) :=
  ∀ f g, inside p f → inside p g → has p (fun e => app f e = app g e)

def pull (p : Completion) :=
  over fun i => ∀ f, inside p f → has p (fun e => lookup p i (app f e))

def meet (p : Completion) :=
  over fun i => over fun j => has p (fun e => lookup p i e ∧ lookup p j e)

def imply (p : Completion) :=
  over fun i => over fun j => has p (fun e => lookup p i e → lookup p j e)

def numbers (p : Completion) :=
  over fun i => has p (fun e => over fun x => lookup p i (pair x e))

def programs (p : Completion) :=
  over fun i => has p (fun e => ∀ x, inside p x → lookup p i (pair x e))

def collect (p : Completion) :=
  over fun i => ∀ e, inside p e → ∃ f, inside p f ∧
    over fun x => app f x = BOT ↔ lookup p i (pair x e)

def test (p : Completion) :=
  BaseClosed p ∧ atom p ∧ pull p ∧ meet p ∧ imply p ∧ numbers p ∧ programs p ∧ collect p

theorem over_iff (P : Completion → Prop) : over P ↔ ∀ n, P (digit n) :=
  ⟨fun h n => h _ ⟨n,rfl⟩,by rintro h _ ⟨n,rfl⟩; exact h n⟩

theorem has_iff (p : Completion) (P : Completion → Prop) :
    has p P ↔ Has (inside p) (rows p) P := by
  constructor
  · rintro ⟨_,⟨n,rfl⟩,h⟩
    exact ⟨n,h⟩
  rintro ⟨n,h⟩
  exact ⟨_,⟨n,rfl⟩,h⟩

theorem test_iff (p : Completion) : test p ↔ Certificate p := by
  simp only [test,atom,pull,meet,imply,numbers,programs,collect,over_iff,has_iff]
  constructor
  · rintro ⟨b,a,r,j,i,n,g,c⟩
    exact ⟨b,a,r,j,i,n,g,c⟩
  rintro ⟨b,a,r,j,i,n,g,c⟩
  exact ⟨b,a,r,j,i,n,g,c⟩

end Check
end Hstar.Observation.Completion.Reflection.Omega
