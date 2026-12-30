module

public import Hstar.Oracle.RouteRecursion
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
public import Hstar.Oracle.ProductPrograms
import Hstar.Oracle.SumPrograms

/-! # Unrestricted recursion bodies with two unary premises
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "Y" => embed (Algebra.denote Term.leastFixedPoint)
local notation "V" => embed (Algebra.denote Term.closure)
local notation "K" => embed (Algebra.denote Term.k)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)

open Generation DataPrograms
local notation "RGT" => embed (Algebra.denote Term.inr)

/-- A carrier presented by a callback enumerator. No test occurs in its public rules. -/
def DataEnum (d : Completion) := ∃ (α : Type) (A : DataPrograms α), A.enum = d

namespace DataEnum

variable {d c e : Completion}

theorem one (x : Completion) : DataEnum (app box x) := ⟨_,DataPrograms.one x,rfl⟩

theorem prod (a : DataEnum d) (b : DataEnum c) : DataEnum (pairEnum d c) := by
  obtain ⟨_,A,rfl⟩ := a
  obtain ⟨_,B,rfl⟩ := b
  exact ⟨_,A.prod B,rfl⟩

theorem sum (a : DataEnum d) (b : DataEnum c) :
    DataEnum (comp d (Orbit.shift Trees.leaf) ⊔ comp c (Orbit.shift RGT)) := by
  obtain ⟨_,A,rfl⟩ := a
  obtain ⟨_,B,rfl⟩ := b
  exact ⟨_,A.sum B,rfl⟩

theorem trees (a : DataEnum d) : DataEnum (Trees.enumerate d) := by
  obtain ⟨_,A,rfl⟩ := a
  exact ⟨_,A.trees,rfl⟩

def scan (d e : Completion) := comp (Orbit.shift e) (guard d)

def body (d e f : Completion) := route e (comp f (guard d))

theorem seeded (a : DataEnum d) (s : app d (app (scan d e) BOT) = BOT)
    (u : UniqueFix (scan d e)) (f : Completion) : Seeded (body d e f) := by
  obtain ⟨_,A,rfl⟩ := a
  exact (A.guard_reads f).seeded s u

theorem unique (a : DataEnum d) (s : app d (app (scan d e) BOT) = BOT)
    (u : UniqueFix (scan d e)) (f : Completion) : UniqueFix (body d e f) :=
  (a.seeded s u f).unique

/-- Use the identity callback to forget the index and join the children. -/
def collect := comp K (app box (app K I))

theorem body_collect (a : DataEnum d) (e : Completion) : body d e collect = scan d e := by
  obtain ⟨_,A,rfl⟩ := a
  have k : comp collect (guard A.enum) = comp K A.enum := by
    apply ext_app
    intro p
    rw [collect,comp_apply,comp_apply,box_at,guard_apply,comp_apply,A.enumerate,A.enumerate]
    simp only [subs_apply,k_apply,identity_apply]
  rw [body,k,route_enum]
  rfl

theorem universal (a : DataEnum d) (s : app d (app (scan d e) BOT) = BOT) :
    UniqueFix (scan d e) ↔ ∀ f, UniqueFix (body d e f) := by
  refine ⟨a.unique s,fun h => ?_⟩
  simpa only [a.body_collect] using h collect

end DataEnum
end Hstar.Observation.Completion
