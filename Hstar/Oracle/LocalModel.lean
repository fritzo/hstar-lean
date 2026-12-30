module

public import Hstar.Oracle.LocalSyntax
public import Hstar.Oracle.FiniteSemantics
import Hstar.Oracle.OrbitData
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.GuardedFormation

/-! # Soundness of the guarded clauses in the completion
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.LocalData
open Generation Shallow DataTerms Reflection.Finite Sequent
open Shallow.Basis (concrete hd_pair tl_pair push_at)
open Formal (first second)
local infixr:60 " ◆ " => Term.comp
local notation "hd" => concrete.hd
local notation "tl" => concrete.tl
local notation "K" => embed (Algebra.denote Term.k)

variable {a : Alphabet} (h : a.OrbitValid)
local notation "D" => domain a
local notation "Z" => value a.z
local notation "N" => value a.s
local notation "ev" => Finite.run (tags_valid h)
local notation "sat" => Finite.Sat (tags_valid h)
def Entails (p q : Cell (Syntax a)) := Finite.Implies (tags_valid h) p q
local notation "imp" => Entails h

def guardQ (a : Alphabet) : Cell (Program (tags a)) := domain a

theorem domain_at (e : Completion) : sat (guardQ a) e ↔ ∃ n, Generation.run Z N n = e := by
  change sat (Cell.eq (code (tags a) (a.choose ◆ a.fixedTerm))
    (Sequent.basis (Program (tags a))).ci) e ↔ _
  rw [eq_at,run_code,value_comp,value_choose,value_fixed,comp_apply,run_ci]
  exact h.toOrbitSplit.recognizes e

theorem grows : Growth imp D where
  seed x _ := by
    change sat ((guardQ a).pull (code (tags a) (.app .k a.z))) x
    rw [pull_at,domain_at h,run_code,value_app,show value .k = K from rfl,k_apply]
    exact ⟨0,rfl⟩
  next x hx := by
    change sat ((guardQ a).pull (code (tags a) a.s)) x
    rw [pull_at,domain_at h,run_code]
    obtain ⟨n,rfl⟩ := (domain_at h x).mp hx
    exact ⟨n+1,rfl⟩

theorem reads : Guarded.Reads imp D (machine a) := by
  intro x hx
  change sat (Cell.eq (code (tags a) (a.k ◆ a.s)) (code (tags a) .inr)) x
  rw [eq_at,run_code,run_code,value_comp,comp_apply]
  obtain ⟨n,rfl⟩ := (domain_at h x).mp hx
  exact h.toOrbitSplit.atNext n

theorem seeded : Guarded.Seeded imp D := by
  intro e he
  let q := Sequent.test (Sequent.basis (Program (tags a))).i
  let d := guardQ a
  let start' := (Sequent.basis (Program (tags a))).plug (code (tags a) (.app .k a.z))
  let next' := (Sequent.basis (Program (tags a))).push
    (dot (code (tags a) a.s) (code (tags a) first)) (code (tags a) second)
  change sat ((q.pull start').meet (bound d (arrow q (q.pull next')))) e at he
  rw [meet_at,pull_at,bound_at] at he
  change sat (bound d q) e
  rw [bound_at]
  intro x hx
  obtain ⟨n,rfl⟩ := (domain_at h _).mp hx
  induction n with
  | zero =>
    have b := he.1
    rw [show start' = (Sequent.basis (Program (tags a))).push
      (code (tags a) (.app .k a.z)) (Sequent.basis (Program (tags a))).i from rfl,
      run_push,run_i,push_at,identity_apply] at b
    change sat q (pair (app (value (.app .k a.z)) e) e) at b
    rw [value_app,show value .k = K from rfl,k_apply] at b
    exact b
  | succ n ih =>
    have m := (domain_at h _).mpr ⟨n,rfl⟩
    have b := (arrow_at _ _ _ _).mp (he.2 _ m) (ih m)
    rw [pull_at] at b
    change sat q (app (ev ((Sequent.basis (Program (tags a))).push
      ((Sequent.basis (Program (tags a))).dot (code (tags a) a.s)
      (Sequent.basis (Program (tags a))).hd) (Sequent.basis (Program (tags a))).tl)) _) at b
    rw [run_push,run_dot,run_hd,run_tl,push_at,comp_apply,hd_pair,tl_pair,run_code] at b
    exact b

theorem comprehension : Collection (Finite.Implies (tags_valid h)) (guardQ a) := by
  intro q p b e _
  obtain ⟨y,hy⟩ := hasKernels_iff.mpr h.toOrbitSplit.selectable.isolated
    (fun x => sat q (pair x e))
  have m := b (pair y e)
  rw [pull_at _ p,run_tl,tl_pair] at m
  apply m
  rw [pull_at,repack,run_push,run_hd,run_tl,push_at,hd_pair,tl_pair,agreement,bound_at]
  intro x hx
  simp only [iffQuery,meet_at,arrow_at,zeros_at,run_hd,run_tl,run_dot,comp_apply,tl_pair,
    hd_pair,pull_at,Basis.lift,run_push,push_at,← iff_iff_implies_and_implies]
  exact hy x ((domain_at h x).mp hx)

theorem model : Guarded.Rules imp D (machine a) where
  toLogic := rebase_logic (Finite.model (tags_valid h))
    (term a a.z) (term a a.s) (term a a.fold)
  toGrowth := grows h
  reads := reads h
  seeded := seeded h
  collect := rebase_collection (comprehension h) (term a a.z) (term a a.s) (term a a.fold)

end Hstar.Observation.Completion.Reflection.LocalData
