module

public import Hstar.Oracle.LoopSpelling
public import Hstar.Oracle.LoopClauseExact
import Hstar.Oracle.LoopDomain
import Hstar.Oracle.LoopAgreement

/-! # Ground conversion for callback induction
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
namespace Loop
namespace Ground
open Reflection.Finite (Alphabet)
open DataTerms (value value_app value_comp)
open LocalData (term)
open UnaryHorn (Congruence)
open Seeded.Ground (Lists instances congruence_of)
open Audit (Generated)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

abbrev Pairs := List (Term × Term)
def log (d : Pairs) : Feedback.Log := ⟨d,[]⟩
def base (a : Alphabet) := Audit.background (fun _ _ => False) a
def setup (a : Alphabet) (d : Pairs) := (log d).extend (base a)

def equations (d : Pairs) := instances (List.ofFn Audit.Basis.law ++ d)
def extra (d : Pairs) := Audit.recorded (fun _ _ => False) (log d)

structure Decoder (a : Alphabet) (d : Pairs) : Prop where
  head : Generated (extra d) (a.k ▹ a.z) .k
  tail : Generated (extra d) (tape a ▹ (a.k ◆ a.s)) (tape a ▹ Term.inr)
  valid : ∀ x y, (x,y) ∈ d → value x = value y

theorem lists (d : Pairs) : Lists (List.ofFn Audit.Basis.law ++ d) (extra d) := by
  intro x y
  rw [List.mem_append,List.mem_ofFn,extra,Audit.recorded,false_or]
  rfl

variable {a : Alphabet} {d : Pairs}

theorem conversion (u : Decoder a d) (x y : Term) :
    term (setup a d) x = term (setup a d) y ↔ Congruence (equations d) x y := by
  rw [equations,congruence_of (lists d)]
  exact Audit.same_of_seed (r := fun _ _ => False) (a := a) (l := log d) u.head x y

theorem reduction (u : Decoder a d) : Reduction (setup a d) where
  beta e := LocalData.convert _ (.extra (.inl (Generated.of_open e)))
  decode := (Audit.same_of_seed (r := fun _ _ => False) (a := a) (l := log d) u.head ..).mpr u.tail

theorem valid (h : a.OrbitValid) (u : Decoder a d) : (setup a d).OrbitValid := by
  have v : (base a).OrbitValid := Audit.background_valid h fun e => False.elim e
  refine ⟨h.toOrbitSplit,?_⟩
  intro x y p
  exact p.elim v.sound (u.valid x y)

def localPairs (a : Alphabet) : Pairs :=
  [(a.k ▹ a.z,Term.k),(tape a ▹ (a.k ◆ a.s),tape a ▹ Term.inr)]

theorem decoded (h : a.OrbitValid) : Decoder a (localPairs a) where
  head := .extra (.inr (.head _))
  tail := .extra (.inr (.tail _ (.head _)))
  valid x y p := by
    simp only [localPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [value_app,h.seed]
      rfl
    rw [value_app,value_app,value_comp,tape_value]
    apply Agree.stream
    intro i
    rw [comp_apply,h.toOrbitSplit.atNext]
    rfl

def theory (a : Alphabet) (op : Term) (d : Pairs) :=
  Clauses.library (stream a) a (atom op) (equations d)

theorem sizes (a : Alphabet) (op : Term) (d : Pairs) :
    (theory a op d).equalities.length = 8 + d.length ∧
      (theory a op d).clauses.length = 13 := by
  refine ⟨?_,rfl⟩
  change (equations d).length = _
  rw [equations,instances,List.length_append,List.length_map,List.length_append,List.length_ofFn]
  exact (Nat.add_assoc 2 6 d.length).symm

theorem theorem_iff (u : Decoder a d) (op x : Term) :
    let b := setup a d
    (theory a op d).Derives () x ↔
      Proof (stream b) b (atom op) ((stream b).accept b) (term b x) :=
  Clauses.library_iff (stream (setup a d)) (conversion u) (atom op) x

private theorem spell {Γ : Power.Ctx} : (x : Power.Term Γ .num) →
    Spelling.term a x = Spelling.term (setup a d) x
  | .var _ => by rw [Spelling.term,Spelling.term]
  | .zero => by rw [Spelling.term,Spelling.term]; rfl
  | .succ x => by rw [Spelling.term,Spelling.term,spell x]; rfl
  | .add x y => by rw [Spelling.term,Spelling.term,spell x,spell y]; rfl
  | .mul x y => by rw [Spelling.term,Spelling.term,spell x,spell y]; rfl

private theorem spell_formula {Γ : Power.Ctx} {op : Term} : (p : Power.Pred Γ) →
    formula a op p = formula (setup a d) op p
  | .eq x y => by rw [formula,formula,spell (d := d) x,spell (d := d) y]
  | .mem x (.var _) => by rw [formula,formula,spell (d := d) x]
  | .mem x (.name p) => by rw [formula,formula,spell (d := d) x,spell_formula p]
  | .bot => by rw [formula,formula]
  | .meet p q => by rw [formula,formula,spell_formula p,spell_formula q]
  | .imp p q => by rw [formula,formula,spell_formula p,spell_formula q]
  | .all _ p => by rw [formula,formula,spell_formula p]; rfl

/-- The target spelling is independent of the ground conversion list. -/
theorem target_setup {Γ : Power.Ctx} {op : Term} (p : Power.Pred Γ) :
    target a op p = target (setup a d) op p := by
  rw [target,target,spell_formula (d := d)]
  rfl

theorem source (h : a.OrbitValid) (u : Decoder a d) {op : Term} (v : Represents a op)
    {Γ : Power.Ctx} (p : Power.Source.Formula Γ) :
    let goal := (theory a op d).Derives () (target a op p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Power.Env Γ, p.trueAt ρ) := by
  dsimp only
  rw [target_setup (d := d)]
  have r := theorem_iff u op (target (setup a d) op p.encode)
  dsimp only at r
  rw [r]
  exact Loop.source (reduction u) (valid h u) v p

end Ground

end Loop

end Hstar.Observation.Completion.Reflection
