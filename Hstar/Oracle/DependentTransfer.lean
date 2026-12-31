module

public import Hstar.Oracle.DependentProgram
import Hstar.Oracle.DependentConversion
import Hstar.Oracle.FamilyPolymorphism

/-! # Proof transfer for the calculus with explicit substitutions -/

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
variable {q : Judgment} (d : Restriction.Base b s)
include d

theorem read (h : Derives q) : Read s q := by
  have k := d.collection.base
  have j := d.collection.wires
  induction h with
  | empty => exact any_ctx k
  | extend _ i => exact Well.context k i
  | unit _ i => exact Family.unit k i
  | codes _ i => exact Observer.universe_well d i
  | el _ _ i l => exact Observer.decode d i l
  | pi _ _ i l => exact Well.pi k i l
  | sigma _ _ i l => exact Well.sigma k i l
  | reindex _ _ _ i l h => exact Well.reindex k j i l h
  | identity _ _ _ i l h => exact Typed.eq k j i l h
  | all _ _ i l => exact Stable.all k l i
  | pull _ _ i l => exact Translation.pull d i l
  | proofs _ _ i l => exact Stable.prop k l i
  | ident => exact Translation.ident d _
  | drop => exact Sub.forget k j ..
  | graph _ _ _ l => exact Related.graph k j l
  | comp _ _ i l => exact compose d i l
  | lift _ _ _ l => exact Translation.lift d _ l
  | refl => exact fun _ _ _ _ _ => Iff.rfl
  | flip _ i => exact fun m e h x y => (i m e h x y).symm
  | chain _ _ i l => exact fun m e h x y => (i m e h x y).trans (l m e h x y)
  | codeEq _ i => exact decode d i
  | subCodes => exact codes_pull d _ _
  | subEl => exact el_pull d _ _ _
  | subPi => exact pi_pull d _ _ _ _
  | subSigma => exact sigma_pull d _ _ _ _
  | subArr => exact arr_pull d _ _ _ _
  | arrConv _ _ _ i => exact arr_conv d _ i
  | cancel => exact Translation.cancel d _ _ _
  | convert _ _ _ i l h => exact cast d i l h
  | symm _ _ i l => exact (equality k j i).symm l
  | trans _ _ _ i l h => exact (equality k j i).trans l h
  | use => exact Typed.var k j ..
  | select _ i => exact Translation.select d i I
  | selfCode => exact Observer.itself d _
  | star => exact Translation.star d _
  | subst _ _ i l => exact Related.reindex k j i l
  | lam _ _ _ l => exact Related.lam k j l
  | app _ _ i l => exact Related.apply k j i l
  | eta _ i => exact Typed.eta k j i
  | beta _ _ i l => exact Typed.beta k j i l
  | funext _ _ i l => exact (Related.funext_iff k j i).mpr l
  | pair _ _ _ _ l h => exact (Related.pair_iff k j).mpr ⟨l,h⟩
  | fst _ i => exact Related.fst k j i
  | snd _ i => exact Related.snd k j i
  | firstPair _ _ _ _ i _ => exact Translation.select d i _
  | secondPair _ _ _ _ _ i => exact Translation.next d i _
  | pairEta _ i => exact Typed.eta_pair k j i
  | transport _ _ _ i l h => exact Related.transport k j i l h
  | witness _ _ _ i _ h => exact (erased k j i ..).mpr h
  | irrelevant _ _ _ i l _ => exact (erased k j i ..).mpr ((erased k j i ..).mp l)
  | read _ _ i l => exact (erased k j i ..).mp l
  | introEq _ _ _ i l h => exact (identity_iff k j i l).mpr h
  | reflectEq _ _ _ i l h => exact (identity_iff k j i l).mp h
  | generalize _ _ i l => exact (forall_iff k j i).mpr l
  | specialize _ _ _ i l h => exact Translation.specialize d i l h

theorem transfer (h : Derives q) : Proves s (target q) :=
  (translates d q).mp (read d h)

omit d in
theorem theorem_of_derivation (b : Bool) (h : Derives q) :
    Proves (Restriction.theory b) (target q) :=
  transfer (Restriction.supports b) h

end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
