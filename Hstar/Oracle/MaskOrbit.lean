module

public import Hstar.Oracle.MaskTests
public import Hstar.Oracle.OrbitStages
import Hstar.Oracle.CompletedOrder

/-! # Singletons as a certified arithmetic alphabet
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
local notation "J" => embed (Algebra.denote Term.j)
local notation "S" => embed (Algebra.denote Term.s)
local notation "K" => embed (Algebra.denote Term.k)
namespace MaskStream
open DataTerms
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp

open Samples.Deflation
local notation "U" => name Set.univ
local notation "R" => value putR
local notation "T" => value readR
local notation "V" => embed (Algebra.denote Term.closure)

open Generation Shallow
open Reflection.Finite (Alphabet)

def decoder := Term.j ▹ (Term.c ▹ readL ▹ Term.k) ▹ (Term.s ▹ more ▹ (Term.inr ◆ previous))
def alphabet : Alphabet := { z := seed, s := next, k := decoder }

theorem decode (p : Completion) :
    app (value decoder) p =
      app (app (value readL) p) K ⊔
        app (app (value more) p) (app (value Term.inr) (app (value previous) p)) := by
  rw [decoder,value_app,value_app,show value .j = J from rfl,j_apply,sup_app,value_app,value_app,
    show value .c = embed (Algebra.denote Term.c) from rfl,tran_apply,value_app,value_app,show value .s = S from rfl,subs_apply,
    value_comp,comp_apply]
  rfl

theorem decode_seed : app (value decoder) (value seed) = K := by
  rw [seed_at,decode,head_first,more_zero,identity_apply,bot_apply,sup_eq_left.mpr (embed_bot_le _)]

theorem decode_succ (n : ℕ) :
    app (value decoder) (number (n+1)) = app (value Term.inr) (number n) := by
  rw [decode,head_next,bot_apply,more_next,identity_apply,previous_at,
    sup_eq_right.mpr (embed_bot_le _)]

theorem orbit_point (n : ℕ) : run (value seed) (value next) n = number n := by
  induction n with
  | zero => exact seed_at
  | succ n ih => rw [run,ih,next_at_number]

theorem valid : alphabet.OrbitValid := by
  refine ⟨OrbitSplit.iff_points.mpr ⟨decode_seed,?_⟩,fun h => False.elim h⟩
  intro n
  change app (value decoder) (app (value next) (run (value seed) (value next) n)) =
    app (value Term.inr) (run (value seed) (value next) n)
  rw [orbit_point,next_at_number,decode_succ]

end MaskStream

end Hstar.Observation.Completion
