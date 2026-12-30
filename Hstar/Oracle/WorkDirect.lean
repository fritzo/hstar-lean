module

public import Hstar.Oracle.WorkSplice
import Hstar.Oracle.WorkAvailable

/-! # A two-variable presentation using ordinary substitution and separate formation
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
namespace Direct
open Flat UnaryHorn Shallow Sequent
open Delta (Program code alphabet)
open Formal (push first second)
open Spell (atom)
open Raw (assign relation)
open Seeded.Clauses (put)
local infixr:60 " ◆ " => Term.comp
local notation "v" => Expr.var (α := ℕ)
local notation "B" => Sequent.basis Program
variable {b : Bool} {s : Bundle}

def rest := [Rejection.rule .left,Rejection.rule .right,Rejection.rule .intro,
  Rejection.rule .elim,Rejection.rule .stable,Rejection.rule .identity,
  Rejection.rule .replace,Pairs.fixed,Annihilator.collectRule,Double.separation]

def list (b : Bool) := FoldPair.chain b :: FoldPair.both b :: rest

def support : Bundle :=
  [two fun z x => ⟨[proves z],proves (z ◆ x)⟩,two fun x y => ⟨[],formed (atom x y)⟩] ++
  unary formed ok

theorem support_ok : Certified support := by
  refine Certified.append (certified_cons (fun σ => pull (σ 0) (σ 1))
    (certified_cons ?_ nil)) (certify_unary fun x => (ok_iff x).symm)
  intro σ _
  change Form (DataTerms.value (atom (σ 0) (σ 1)))
  rw [atom_value]
  exact Form.atom _ _

def premise (a : Alias.Policy) (σ : ℕ → Term) (p : Mixed.Pattern) :=
  if p = Raw.ok (v 0) then formed (σ 0)
  else if p = Raw.ok (v 1) then formed (σ 1)
  else Alias.entry a σ p

def row (a : Alias.Policy) (c : Clause Unit) : Family := fun σ =>
  ⟨c.inputs.map (premise a σ),proves (Alias.key a c.output σ)⟩

abbrev Plan := Clause Unit → Alias.Policy
def theory (b : Bool) (a : Plan) :=
  (Alias.background ++ support) ++ (list b).map (fun c => row (a c) c)

theorem premise_iff (a : Alias.Policy) (σ : ℕ → Term) (p : Mixed.Pattern) :
    (premise a σ p).True ↔ (inject (Mixed.instanceAt σ p)).True := by
  unfold premise
  split
  · next h => subst p; exact (ok_iff _).symm
  split
  · next h => subst p; exact (ok_iff _).symm
  exact Alias.inline ..

theorem sound_original {c : Clause Unit} (i : c ∈ list b) (σ : ℕ → Term) :
    (raw (Mixed.plain c) σ).Sound := by
  have j : c ∈ FoldPair.zero b ∨ c ∈ Annihilator.rules := by
    simp only [list,rest,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl|m
    · exact Or.inl (.tail _ (List.mem_append_left _ (.head _)))
    · exact Or.inl (.tail _ (List.mem_append_left _ (.tail _ (.head _))))
    right
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · iterate 4 apply List.Mem.tail
      exact .head _
    · iterate 5 apply List.Mem.tail
      exact .head _
    · iterate 7 apply List.Mem.tail
      exact .head _
    · iterate 8 apply List.Mem.tail
      exact .head _
    · iterate 9 apply List.Mem.tail
      exact .head _
    · iterate 10 apply List.Mem.tail
      exact .head _
    · iterate 11 apply List.Mem.tail
      exact .head _
    · iterate 13 apply List.Mem.tail
      exact .head _
    · iterate 12 apply List.Mem.tail
      exact .head _
    · exact .head _
  rcases j with j | j
  · exact core_certified b _ (inside (List.Subset.refl _) j) σ
  have t : Mixed.plain c ∈ Annihilator.Feedback.rules := .tail _
    (List.mem_append_right _ (List.mem_map_of_mem j))
  intro h
  apply (inject_true _).mpr (Annihilator.Feedback.model _ t σ ?_)
  intro p hp
  exact (inject_true _).mp (List.forall_iff_forall_mem.mp h _ (List.mem_map_of_mem hp))

theorem model (b : Bool) (a : Plan) : Certified (theory b a) := by
  have t := core_certified b
  rw [Alias.unpack] at t
  apply Certified.append ((t.sub (fun _ i => List.mem_append_left _ i)).append support_ok)
  intro r i σ h
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp i
  apply (Alias.inline (a c) σ (.fact () c.output)).mpr
  apply sound_original m σ
  apply List.forall_iff_forall_mem.mpr
  intro p j
  obtain ⟨q,u,rfl⟩ := List.mem_map.mp j
  exact (premise_iff (a c) σ q).mp (List.forall_iff_forall_mem.mp h _ (List.mem_map_of_mem u))

end Direct

end Hstar.Observation.Completion.Reflection.Work
