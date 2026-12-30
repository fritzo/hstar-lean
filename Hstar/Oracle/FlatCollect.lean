module

public import Hstar.Oracle.SequentLanguage
public import Hstar.Oracle.FlatRules
import Hstar.Oracle.FixRespectFlat

/-! # Comprehension on the outputs of unranked queries
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Flat
open Sequent Shallow
variable {U : Type} [Frame U]
local notation "B" => Sequent.basis U
local notation "hd" => Shallow.Basis.hd (Sequent.basis U)
local notation "tl" => Shallow.Basis.tl (Sequent.basis U)
local notation "comp" => Shallow.Basis.dot (Sequent.basis U)
local notation "Q" => Cell (Bare U)
local notation "conj" => Shallow.Basis.push (Sequent.basis U)
local notation "atom" => Shallow.Basis.atom (Sequent.basis U)
local notation "deny" => Shallow.Basis.all (Sequent.basis U)
local notation "pack" => repack U
local notation "fail" => failure U

def implies (p q : U) := negative (conj p (negative q))

theorem erase_arrow (p q : Q) : erase (arrow p q) = implies (erase p) (erase q) := by
  rw [arrow,erase_neg,erase_meet,erase_neg,implies]

def agrees (d m q : U) :=
  let t := comp q ((B).lift tl)
  let both := conj (implies m t) (implies t m)
  deny (negative (implies (comp d hd) both))

/-- The membership field operates on the newest datum and the name
immediately below it. The query skips that name. -/
def Collect (r : U → U → Prop) (d m : U) :=
  ∀ q, r q q → r (deny (agrees d m q)) fail

theorem erase_agrees (d m q : Q) :
    erase (bound d (iffQuery m (q.pull ((B).lift tl)))) =
      agrees (erase d) (erase m) (erase q) := by
  rw [bound,erase_all,erase_arrow,iffQuery,erase_meet,erase_arrow,erase_arrow]
  erw [erase_pull (U := U) d hd,erase_pull (U := U) q ((B).lift tl)]
  rfl

theorem covers {r : U → U → Prop} (c : Steps r) {d m : Q}
    (h : Collect r (erase d) (erase m)) (q : Q) :
    Covers (entail r) (bound d (iffQuery m (q.pull ((B).lift tl)))) := by
  apply c.logic.use_existence
  rw [entail,FixRespect.erase_reject,erase_agrees]
  have e : erase (absurdQ (Bare U)) = fail := erase_eq (U := U) _ _
  rw [e]
  exact h _ (c.reflexive q)

end Flat

end Hstar.Observation.Completion.Reflection
