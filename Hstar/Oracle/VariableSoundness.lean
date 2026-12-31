module

public import Hstar.Oracle.VariableInterpretation
import Hstar.Oracle.VariableFormation
import Hstar.Oracle.VariableTerms
import Hstar.Oracle.VariableProofs

/-! # A source derivation is sound for every choice of relations at other codes -/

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
namespace Parametric
variable {g h l : Telescope} {a c : SortExpr} {p : Proposition}
local notation "X" => DependentSyntax.Expr
variable {v w z : X}
local infixl:65 " •ₐ " => o.ap
namespace Catalog
variable {q : Catalog o} (m : Actions o)

include m

theorem sound (q : Catalog o) {j : Judgment} (h : Derives j) : q.Satisfies j := by
  induction h with
  | empty => exact ⟨fun _ => trivial,fun _ _ => trivial⟩
  | extend _ i => exact Forms.extend i
  | unit _ i => exact Catalog.unit i
  | codes _ i =>
    apply Catalog.el i
    exact fun _ _ _ => (m.const ..).trans (m.const ..).symm
  | el _ _ i l => exact Catalog.el i fun e f r => (q.codes_at m ..).mp (l e f r)
  | pi _ _ i l => exact Catalog.pi m i l
  | sigma _ _ i l => exact Catalog.sigma m i l
  | reindex _ _ _ i l k => exact Catalog.reindex i l k
  | identity _ _ _ i l k => exact proposition i l k
  | all _ _ i l => exact forallProp m i l
  | pull _ _ i l => exact fun {_ _} r => i (l _ _ r)
  | proofs _ _ i l => exact proof i l
  | ident =>
    intro e f r
    rw [term,m.identity,m.identity]
    exact r
  | drop => exact fun _ _ h => And.left h
  | graph _ _ _ l => exact Catalog.graph m l
  | comp _ _ i l => exact mapsSub m i l
  | lift _ _ _ l => exact mapsLift m l _
  | refl => exact fun _ _ _ _ => Iff.rfl
  | flip _ i => exact fun e h x y => (i e h x y).symm
  | chain _ _ i l => exact fun e h x y => (i e h x y).trans (l e h x y)
  | codeEq _ i => exact Catalog.decode m i
  | subCodes => exact code_pull m _ _
  | subEl => exact Catalog.el_pull m _ _ _
  | subPi => exact Catalog.pi_pull m _ _ _ _
  | subSigma => exact Catalog.sigma_pull m _ _ _ _
  | subArr => exact Catalog.arr_pull m _ _ _ _
  | arrConv _ _ _ i => exact Catalog.arr_conv m _ i
  | cancel => exact Catalog.cancel m _ _ _
  | convert _ _ _ i l h => exact Catalog.cast i l h
  | symm _ _ i l => exact Catalog.symm i l
  | trans _ _ _ i l h => exact Catalog.trans i l h
  | use => exact fun _ _ h => And.right h
  | select _ i =>
    intro e f r
    simp only [DependentSyntax.Expr.graph,term,m.dot,m.push_at,m.couple_first]
    exact i e f r
  | selfCode =>
    intro e f _
    rw [q.codes_at m,term,m.const,m.const]
  | star =>
    intro e f _
    rw [atType,term,m.const,m.const]
    exact ⟨rfl,rfl⟩
  | subst _ _ i l => exact substitute m i l
  | lam _ _ _ l => exact lambda m l
  | app _ _ i l => exact Catalog.apply m i l
  | eta _ i => exact Catalog.eta m i
  | beta _ _ i l => exact Catalog.beta m i l
  | funext _ _ _ l => exact Catalog.funext m l
  | pair _ _ _ _ l h => exact Catalog.pair m l h
  | fst _ i => exact Catalog.fst m i
  | snd _ i => exact Catalog.snd m i
  | firstPair _ _ _ _ i _ =>
    intro e f r
    simp only [term,m.dot,m.push_at,m.couple_first]
    exact i _ _ r
  | secondPair _ _ _ _ _ i =>
    intro e f r
    simp only [term,m.dot,m.push_at,m.couple_second]
    exact i _ _ r
  | pairEta _ i => exact Catalog.pairEta m i
  | transport _ _ _ i l h => exact Catalog.transport m i l h
  | witness _ _ _ i _ h => exact Catalog.witness i h
  | irrelevant _ _ _ _ l _ => exact erase l _
  | read _ _ _ l => exact forget l
  | introEq _ _ _ _ _ h => exact fun e r => h e e r
  | reflectEq _ _ _ i l h => exact reflect i l h
  | generalize _ _ _ l => exact Catalog.generalize m l
  | specialize _ _ _ _ l h => exact Catalog.specialize m l h

end Catalog
end Parametric
end Translation
end Hstar.Observation.Completion.Reflection.FirstOrder
