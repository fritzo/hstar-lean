module

public import Hstar.Cut.NeutralApplication

/-! Finite normal Böhm trees have explicit cut-program certificates. -/

@[expose] public section

namespace Hstar

mutual

def Bohm.toCut {n : Nat} : Bohm n → CutProgram n
  | .bot => .bot
  | .top => .top
  | .join a b => .join a.toCut b.toCut
  | .lam b => .lam b.toCut
  | .kon b => .kon b.toCut
  | .head v args => (CutProgram.var v).apps args.toCutList

def BohmArgs.toCutList {n : Nat} : BohmArgs n → List (CutProgram n)
  | .nil => []
  | .cons b bs => b.toCut :: bs.toCutList

end

open Observation (Behavior)

mutual

theorem Bohm.denote_toCut {n : Nat} (b : Bohm n) (env : Fin n → Behavior) :
    b.toCut.denote env = b.denote env :=
  match b with
  | .bot => (CutProgram.denote_bot env).trans (Bohm.denote_bot env).symm
  | .top => (CutProgram.denote_top env).trans (Bohm.denote_top env).symm
  | .join a b => by
    rw [Bohm.toCut, CutProgram.denote_join, Bohm.denote_join, a.denote_toCut, b.denote_toCut]
  | .lam b => by
    apply Observation.Behavior.ext
    intro x
    rw [Bohm.toCut, CutProgram.denote_lam_apply, Bohm.denote_lam_apply, b.denote_toCut]
  | .kon b => by
    apply Observation.Behavior.ext
    intro x
    rw [Bohm.toCut, CutProgram.denote_kon_apply, Bohm.denote_kon_apply, b.denote_toCut]
  | .head v args => by
    rw [Bohm.toCut, CutProgram.denote_apps, Bohm.denote_head_values, args.values_toCutList]
    rfl

theorem BohmArgs.values_toCutList {n : Nat} (bs : BohmArgs n) (env : Fin n → Behavior) :
    bs.toCutList.map (CutProgram.denote env) = bs.values env :=
  match bs with
  | .nil => rfl
  | .cons b bs => congrArg₂ List.cons (b.denote_toCut env) (bs.values_toCutList env)

end

mutual

def Bohm.cutNormalization {n : Nat} (b : Bohm n) : CutNormalization b.toCut [] :=
  match b with
  | .bot => .bot []
  | .top => .top []
  | .join a b => .join a.cutNormalization b.cutNormalization
  | .lam b => .lam b.cutNormalization
  | .kon b => .kon b.cutNormalization
  | .head v args => CutNormalization.apps args.toCutList (by
      simpa only [List.append_nil] using CutNormalization.var v args.cutNormalizations)

def BohmArgs.cutNormalizations {n : Nat} (bs : BohmArgs n) : CutNormalizations bs.toCutList :=
  match bs with
  | .nil => .nil
  | .cons b bs => .cons b.cutNormalization bs.cutNormalizations

end

end Hstar
