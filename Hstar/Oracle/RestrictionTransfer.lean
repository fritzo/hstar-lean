module

public import Hstar.Oracle.InternalCollection
public import Hstar.Oracle.RestrictionEquations
import Hstar.Oracle.ProgramBeta

/-! # Exporting restrictions through the unary proof calculus -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Restriction
local notation "U" => Dependent.Domain.Spell.classifier
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "BOT" => Term.bottom
local notation "V" => Term.closure
local infixl:65 " •ₐ " => o.ap
local infixr:60 " ∘ₐ " => product o
local infixr:55 " ⊔ₐ " => Indexed.combine o
local notation "u" => o.post U
local notation "idA" => o.const I
variable {f g h k x y z r t : A}
local notation "D" => Term.div
local notation "E" => (Term.c ▹ I)
local notation "lo" => o.const BOT
local notation "hi" => o.const Term.top
variable {p : A}
open Work.Signed

def theory (b : Bool) := Collection.theory b ++ (close Four.equations ++ Native.bridges)

theorem sound (b : Bool) : Certified (theory b) :=
  (Collection.sound b).append (Four.certified.append Native.bridges_ok)

structure Base (b : Bool) (s : Bundle) : Prop where
  collection : Collection.Base b s
  equations : close Four.equations ⊆ s
  bridges : Native.bridges ⊆ s

theorem supports (b : Bool) : Base b (theory b) :=
  ⟨(Collection.instance_base b).extend (fun _ k => List.mem_append_left _ k),
    fun _ k => List.mem_append_right _ (List.mem_append_left _ k),
    fun _ k => List.mem_append_right _ (List.mem_append_right _ k)⟩

namespace Base
variable (d : Base b s)
include d

theorem extend {w : Bundle} (k : s ⊆ w) : Base b w :=
  ⟨d.collection.extend k,List.Subset.trans d.equations k,List.Subset.trans d.bridges k⟩

theorem model (m : Interprets o s) : Model o :=
  Four.full (d.collection.interpret m) (Four.recover m d.equations)

theorem proves : Proves s (claim ax) := by
  apply by_models d.collection.base d.collection.wires
  exact fun m => ax_iff.mpr (d.model m).law

theorem compile {w : Bundle} (k : ∀ c ∈ w, ∀ σ, Native.Fragment (c σ))
    (h : ∀ {A : Type} [Nonempty A] {o : Ops A}, Collection.Interp o b s → Four o → Model o →
      ∀ c ∈ w, ∀ σ, NativeLaw.SoundIn o (c σ)) : Conservative s w :=
  NativeLaw.compile d.collection.base d.collection.wires d.bridges k fun m =>
    h (d.collection.interpret m) (Four.recover m d.equations) (d.model m)

end Base

theorem theorem_of_four (b : Bool) : Proves (theory b) (claim ax) := (supports b).proves

end Restriction
end Hstar.Observation.Completion.Reflection.FirstOrder
