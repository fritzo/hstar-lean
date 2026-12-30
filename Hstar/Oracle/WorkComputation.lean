module

public import Hstar.Oracle.WorkDirect
import Hstar.Oracle.ShortExchange
import Hstar.Oracle.WorkCancelTransfer

/-! # The sixteen logical clauses need only computation for the lower bound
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
open Loop.Ground (scott_decoder conversion)
def equations := (Mixed.given Audit.Short.law ++ Mixed.base).map raw
def fragment (b : Bool) (a : Plan) :=
  equations ++ support ++ (list b).map (fun c => row (a c) c)

theorem included (b : Bool) (a : Plan) : fragment b a ⊆ theory b a := by
  have e : equations ⊆ Alias.background := by
    intro c h
    obtain ⟨k,m,rfl⟩ := List.mem_map.mp h
    apply List.mem_map_of_mem
    simp only [Leibniz.extend,List.mem_append,List.mem_cons] at *
    tauto
  intro c h
  simp only [fragment,theory,List.mem_append] at h ⊢
  exact h.imp_left (fun j => j.imp_left fun k => e k)

theorem basic (h : equations ⊆ s) {x y : Term} (e : code x = code y) :
    Proves s (.eq x y) := by
  apply of_mixed h (f := .eq x y)
  apply (Mixed.swap (List.Subset.refl Mixed.base) _).mpr
  have u : Congruence (Mixed.library []).equalities x y := (conversion scott_decoder ..).mp e
  apply (Mixed.of_equation (l := Mixed.library []) u).weaken
  intro c m
  change c ∈ (Mixed.base ++ Mixed.given Audit.Basis.law) ++ [] at m
  simp only [List.mem_append,List.not_mem_nil] at m ⊢
  tauto

theorem exchange (h : equations ⊆ s) (a : Alias.Policy) (σ : ℕ → Term)
    (p : Mixed.Pattern) :
    Proves s (Alias.entry a σ p) ↔ Proves s (inject (Mixed.instanceAt σ p)) := by
  cases p with
  | eq => exact Iff.rfl
  | fact _ p =>
    have e := basic h (Alias.same a p σ)
    exact ⟨fun i => .yes i e,fun i => .yes i (.symm e)⟩

end Direct

end Hstar.Observation.Completion.Reflection.Work
