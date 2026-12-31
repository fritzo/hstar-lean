module

public import Hstar.Oracle.LeanVectorArrows
public import Hstar.Oracle.BitStreams
import Hstar.Oracle.CompletedOrder

/-! # Embed a sequence of bits by replicating each answer across the next vector -/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.ScottData.LeanVec
open DataTerms (value value_app value_comp)
local infixl:70 " •ₐ " => app
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "K" => Term.k
local notation "B" => Term.b
local notation "S" => Term.s
local notation "L" => (Term.app Term.c Term.b)

open StreamOrder (bit)
def fill := fold (K ▹ K) (K ▹ (S ▹ cons))

theorem fill_at (a : Completion) (n : ℕ) :
    value fill •ₐ size n •ₐ a = encode (List.replicate n a) := by
  induction n with
  | zero => rw [fill,size_zero,empty,value_app,vk]; rfl
  | succ n ih =>
    rw [fill,size_succ,full,value_app,vk,value_app,vs,← fill,ih,List.replicate_succ,encode]
    rfl

def repeats (s : ℕ → Bool) : Arrow Bool Bool :=
  fun n _ => Vector.replicate n (s (n-1))

theorem repeats_at (s : ℕ → Bool) (n : ℕ) (x : Vector Bool n) :
    name bit (repeats s n x) = encode (List.replicate n (bit (s (n-1)))) := by
  rw [repeats,name,Vector.toList_replicate,List.map_replicate]

def Spells (s : ℕ → Bool) (u : Completion) := ∀ n, u •ₐ size n = bit (s n)

def inflate := (B ▹ K) ◆ (S ▹ fill) ◆ (L ▹ rest)

theorem inflate_at (u z x : Completion) :
    value inflate •ₐ u •ₐ z •ₐ x = value fill •ₐ z •ₐ (u •ₐ (value rest •ₐ z)) := by
  simp only [inflate,value_comp,value_app,comp_apply,vc,vb,vs,vk]

theorem promote {u : Completion} {s : ℕ → Bool} (h : Spells s u) :
    Runs bit bit (value inflate •ₐ u) (repeats s) := by
  intro n x
  rw [inflate_at,fill_at,repeats_at]
  cases n with
  | zero => rfl
  | succ n => rw [size_succ,rest_at,h,Nat.succ_sub_one]

end Hstar.Observation.Completion.ScottData.LeanVec
