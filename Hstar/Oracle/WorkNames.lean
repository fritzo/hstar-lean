module

public import Hstar.Oracle.WorkAdmit
public import Hstar.Oracle.WorkSplice
import Hstar.Oracle.WorkRename

/-! # Optional application forms of induction, substitution and comprehension
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Alias
open Hstar.Algebra Flat UnaryHorn
open Delta (code red)
local infixl:70 " ▹ " => Term.app
local notation "E" => Expr ℕ
local notation "v(" t ")" => (Algebra.denote t : Audit.Open)
open Seeded.Clauses (put dot sub)
local notation "p" => Expr.var (0 : ℕ)

def invariantBody : E :=
  let h := Expr.const Formal.first
  let t := Expr.const Formal.second
  let call (x : E) := sub t (dot x h)
  let q := Raw.neg (Raw.atom (call (dot h h)) (call (dot t h)))
  let a := Raw.deny (put (dot p h) q)
  put a (dot a (.var 1))

theorem invariant_shape : Pairs.fixed.inputs = [.fact () invariantBody] := rfl

def premise (flip : Bool) := name2 flip invariantBody
def result (flip : Bool) := name2 flip Pairs.fixed.output
def request := name1 Annihilator.collectRule.output
def substitution := name1 Leibniz.substitute.output

def inductionKeys (flip : Bool) : Bundle :=
  [two fun x y => ⟨[proves (premise flip ▹ x ▹ y)],proves (result flip ▹ x ▹ y)⟩]
def requests : Bundle :=
  [one fun x => ⟨[formed x],proves (request ▹ x)⟩,
   one fun x => ⟨[formed x],proves (substitution ▹ x)⟩]

theorem listed (a : Policy) {c : Clause Unit} (j : Mixed.plain c ∈ list false) (σ : ℕ → Term) :
    (row a (Mixed.plain c) σ).Sound :=
  rows_ok (fun _ => a) false _ (List.mem_map_of_mem j) σ

theorem fixed_member : Mixed.plain Pairs.fixed ∈ list false := by
  apply List.mem_map_of_mem
  apply List.mem_append_left
  apply List.mem_append_left
  iterate 9 apply List.Mem.tail
  exact .head _

theorem induction_ok (flip : Bool) : Certified (inductionKeys flip) := by
  refine certified_cons ?_ nil
  intro σ
  cases flip
  · exact listed (fun _ => some false) fixed_member σ
  let τ := fun i : ℕ => if i = 0 then σ 1 else σ 0
  exact listed (fun _ => some true) fixed_member τ

theorem requests_ok : Certified requests := by
  have u : Mixed.plain Annihilator.collectRule ∈ list false :=
    List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ (.head _)))
  have v : Mixed.plain Leibniz.substitute ∈ list false :=
    List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _
      (.tail _ (.tail _ (.head _)))))
  refine certified_cons ?_ (certified_cons ?_ nil)
  · intro σ i
    have j : (ok (σ 0)).True := (ok_iff _).mpr i
    have a := (inline (fun _ => some false) σ (Raw.ok p)).mpr j
    exact listed (fun _ => some false) u σ a
  intro σ i
  have j : (ok (σ 0)).True := (ok_iff _).mpr i
  exact listed (fun _ => some false) v σ ((inline _ σ (Raw.ok p)).mpr j)

def unfoldOne (q : E) := one fun x => Rule.mk []
  (.eq (name1 q ▹ x) (q.eval (fun _ => x)))
def unfoldTwo (flip : Bool) (q : E) := two fun x y => Rule.mk []
  (.eq (name2 flip q ▹ x ▹ y) (q.eval (fun i => if decide (i = 0) == flip then y else x)))

def expansion (flip : Bool) : Bundle :=
  [unfoldOne Annihilator.collectRule.output,unfoldOne Leibniz.substitute.output,
    unfoldTwo flip invariantBody,unfoldTwo flip Pairs.fixed.output]

theorem expansion_admissible (flip : Bool) : Admits (expansion flip) := by
  intro s b d c i σ _
  simp only [expansion,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl|rfl
  · exact equation d false Annihilator.collectRule.output (fun _ => σ 0)
  · exact equation d false Leibniz.substitute.output (fun _ => σ 0)
  · cases flip
    · exact equation d false invariantBody (fun i => if i = 0 then σ 0 else σ 1)
    exact equation d true invariantBody (fun i => if i = 0 then σ 1 else σ 0)
  cases flip
  · exact equation d false Pairs.fixed.output (fun i => if i = 0 then σ 0 else σ 1)
  exact equation d true Pairs.fixed.output (fun i => if i = 0 then σ 1 else σ 0)

end Alias

end Hstar.Observation.Completion.Reflection.Work
