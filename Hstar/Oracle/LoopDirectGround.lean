module

public import Hstar.Oracle.LoopArithmetic
import Hstar.Oracle.LoopAdequacy
import Hstar.Oracle.LoopDecoder
import Hstar.Oracle.LoopGrowth
import Hstar.Oracle.LoopRead
import Hstar.Oracle.LoopReplay
import Hstar.Oracle.GuardedTranslation
import Hstar.Oracle.SourceTranslation
import Hstar.Oracle.UnaryHomEntries
public import Hstar.Oracle.LoopDirectReplay
public import Hstar.Oracle.RankFoldSound
import Hstar.Oracle.LoopDirectImage
import Hstar.Oracle.LoopRanks

/-! # Arithmetic with the direct clauses

Translation needs only canonical iterators. Soundness uses canonical
iterators after identifying programs with equal denotations.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection.Loop.Direct
open Power (Ctx Pred Env)
open Reflection.Finite (Alphabet)
open RankFold (Count identify semantic semantic_valid run_identify)
open LocalData (tags tags_valid term)
open Ground (Pairs setup Decoder)
variable {a : Alphabet} {op : Term} {Γ : Ctx} {d : Pairs}

theorem canonical (op : Term) (e : Reduction a) {p : Pred Γ} (u : Power.Deriv .full p) :
    Proof (stream a) a (atom op) Count (term a (target a op p)) := by
  rw [target_key]
  let r := Replay.Derives (stream a) a (atom op) Count
  have l : Sequent.Logic (fun x y : Sequent.Cell (LocalData.Syntax a) => r x y) :=
    LocalData.rebase_logic (Replay.logic (b := stream a) (accept := Count)
      (atom op) e.computes (fun i => i)) (term a a.z) (term a a.s) (term a a.fold)
  have w := Replay.invariant (b := stream a) (accept := Count) (atom op) e.computes (fun i => i)
  have t := Replay.collects (b := stream a) (accept := Count) (atom op) e.computes (fun i => i)
  exact Sequent.Guarded.Iteration.sorted (s := sorts a op) l (e.growth l) (e.reads l)
    (initial op l e w) (cover op l t) u

theorem sound (h : a.OrbitValid) (v : Represents a op)
    {p q : Sequent.Cell (Finite.Program (tags a))}
    (d : Has (stream a) a (atom op) (Board.Unary.key p q)) :
    Finite.Implies (tags_valid h) p q := by
  have i := image_accept h d
  dsimp only at i
  rw [(identify h).pairKey] at i
  have t := Loop.correct (semantic_valid h) v i
  simpa only [Finite.Implies,Finite.Sat,Board.Unary.Hom.cell,run_identify] using t

def theory (a : Alphabet) (op : Term) (d : Pairs) : UnaryHorn.Library Unit :=
  ⟨Ground.equations d,clauses (stream a) a (atom op)⟩

theorem sizes (a : Alphabet) (op : Term) (d : Pairs) :
    (theory a op d).equalities.length = 8 + d.length ∧
      (theory a op d).clauses.length = 13 :=
  ⟨(Ground.sizes a op d).1,rfl⟩

theorem theorem_iff (u : Decoder a d) (op x : Term) :
    let t := setup a d
    (theory a op d).Derives () x ↔ Has (stream t) t (atom op) (term t x) :=
  UnaryHorn.proof_iff (a := tags (setup a d)) (Ground.conversion u) _ () _

/-- Raw proofs sit between the two canonical rank calculi, one using
generated equations and the other equality of denotations. -/
theorem all_keys (h : a.OrbitValid) (u : Decoder a d) (op x : Term) :
    let canon (t : Alphabet) := Proof (stream t) t (atom op) Count (term t x)
    let goal := (theory a op d).Derives () x
    (canon (setup a d) → goal) ∧ (goal → canon (semantic a)) := by
  have e := Ground.reduction u
  have v := Ground.valid h u
  have i := theorem_iff u op x
  exact ⟨fun j => i.mpr (replay e.accepts e.computes (tags_valid v) j),
    fun j => image v (i.mp j)⟩

theorem compile (h : a.OrbitValid) (u : Decoder a d) (op : Term)
    (p : Power.Source.Formula Γ) (j : Power.Source.Proof [] p) :
    (theory a op d).Derives () (target a op p.encode) := by
  apply (all_keys h u op _).1
  rw [Ground.target_setup (d := d)]
  exact canonical op (Ground.reduction u) j.compile

theorem correct (h : a.OrbitValid) (u : Decoder a d) (v : Represents a op)
    (p : Power.Source.Formula Γ)
    (j : (theory a op d).Derives () (target a op p.encode)) : ∀ ρ : Env Γ, p.trueAt ρ := by
  have m := (theorem_iff u op _).mp j
  rw [Ground.target_setup (d := d),target_key] at m
  have h' := Ground.valid h u
  exact fun ρ => (p.meaning ρ).mp (entails_open h' v p.encode ρ (sound h' v m))

theorem source (h : a.OrbitValid) (u : Decoder a d) (v : Represents a op)
    (p : Power.Source.Formula Γ) :
    let goal := (theory a op d).Derives () (target a op p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  ⟨compile h u op p,correct h u v p⟩

def standard := theory Ground.scott .j []

theorem standard_size : standard.equalities.length = 8 ∧ standard.clauses.length = 13 :=
  ⟨rfl,rfl⟩

theorem arithmetic (p : Power.Source.Formula Γ) :
    let goal := standard.Derives () (target Ground.scott .j p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  source Ground.scott_valid Ground.scott_decoder Ground.scott_domain p

theorem orbit (h : a.OrbitValid) (p : Power.Source.Formula Γ) :
    let op := Term.comp .j a.k
    let goal := (theory a op (Ground.localPairs a)).Derives () (target a op p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  source h (Ground.decoded h) (unboxed h) p

theorem singletons (p : Power.Source.Formula Γ) :
    let a := MaskStream.alphabet
    let goal := (theory a .j (Ground.localPairs a)).Derives () (target a .j p.encode)
    (Power.Source.Proof [] p → goal) ∧ (goal → ∀ ρ : Env Γ, p.trueAt ρ) :=
  source MaskStream.valid (Ground.decoded MaskStream.valid) direct p

end Hstar.Observation.Completion.Reflection.Loop.Direct
