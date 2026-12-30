module

import Hstar.Oracle.AnnihilatorReplay
import Hstar.Oracle.SourceTranslation
public import Hstar.Oracle.WorkAvailable
public import Hstar.Oracle.WorkComputation
import Hstar.Oracle.WorkDirectRead

/-! # Translating full arithmetic without a generator or a combined classical clause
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
variable {a : Plan} (i : fragment b a ⊆ s)
local notation "T" => available s
include i
local notation "H" => Shallow.Basis.hd B
local notation "J" => Shallow.Basis.tl B
local notation "conj" => Shallow.Basis.push B
local notation "comp" => Shallow.Basis.dot B

theorem chain {x y z : Program} (u : relation T x y) (j : relation T y z) :
    relation T x z := by
  have h : FoldPair.access b T (conj x y) → relation T (comp J (conj x y)) z →
      relation T (comp H (conj x y)) z :=
    by intro f g; cases b <;> exact closed i _ (.head _) (assign [conj x y,z]) ⟨f,g⟩
  have t := h (FoldPair.access_pair u)
  erw [(B).hd_push,(B).tl_push] at t
  exact t j

theorem both {x y z : Program} (u : relation T x y) (j : relation T x z) :
    relation T x (conj y z) := by
  have h : FoldPair.access b T (conj x y) → relation T (comp H (conj x y)) z →
      relation T (comp H (conj x y)) (conj (comp J (conj x y)) z) :=
    by intro f g; cases b <;> exact closed i _ (.tail _ (.head _)) (assign [conj x y,z]) ⟨f,g⟩
  have t := h (FoldPair.access_pair u)
  erw [(B).hd_push,(B).tl_push] at t
  exact t j

theorem action (x z : Program) (u : T () z) : T () (comp z x) := by
  obtain ⟨p,rfl⟩ : ∃ p, code p = z := ⟨z.out,Quotient.out_eq z⟩
  obtain ⟨q,rfl⟩ : ∃ q, code q = x := ⟨x.out,Quotient.out_eq x⟩
  exact (key i (p ◆ q)).mpr (act i p q ((key i p).mp u))

theorem original : Closed Annihilator.rules T := by
  intro c m ρ
  have j : c ∈ rest ∨ c = Rejection.rule .test ∨ c = Rejection.rule .trans ∨
      c = Rejection.rule .pull ∨ c = Rejection.rule .meet := by
    change c ∈ Double.separation :: Leibniz.original Annihilator.collectRule at m
    simp only [Leibniz.original,rest,List.mem_cons,List.not_mem_nil] at m ⊢
    tauto
  rcases j with h|rfl|rfl|rfl|rfl
  · exact closed i _ (.tail _ (.tail _ h)) ρ
  · exact fun _ => (key i _).mpr (start i first second)
  · exact fun u => chain i (x := ρ 0) (y := ρ 1) (z := ρ 2) u.1 u.2
  · exact fun u => action i _ (ρ 0) u.1
  exact fun u => both i (x := ρ 0) (y := ρ 1) (z := ρ 2) u.1 u.2

theorem positiveSource {Γ : Power.Ctx} {p : Power.Source.Formula Γ} (u : Power.Source.Proof [] p) :
    Proves s (target p) := by
  apply (key i _).mp
  have j : code (Annihilator.Literal.target alphabet p.encode) = _ :=
    Annihilator.Literal.target_eq alphabet p.encode
  rw [j]
  exact Annihilator.compile (Annihilator.read (original i) Delta.red.computes) u.compile

omit i

variable (d : theory b a ⊆ s)
include d

theorem source {Γ : Power.Ctx} {p : Power.Source.Formula Γ} (u : Power.Source.Proof [] p) :
    Proves s (target p) := positiveSource (List.Subset.trans (included _ _) d) u

theorem arithmetic (m : Certified s) {Γ : Power.Ctx} (q : Power.Source.Formula Γ) :
    (Power.Source.Proof [] q → Proves s (target q)) ∧
    (Proves s (target q) → ∀ ρ : Power.Env Γ, q.trueAt ρ) :=
  ⟨source d,fun j => (Annihilator.Feedback.exactly q).mp (j.sound m)⟩

end Direct

end Hstar.Observation.Completion.Reflection.Work
