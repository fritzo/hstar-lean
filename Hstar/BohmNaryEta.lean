module

public import Hstar.BohmEta
public import Hstar.HeadReadback

/-! Finite eta expansion and comparison at arbitrary arity. -/

@[expose] public section

namespace Hstar

def Bohm.bindAll : {n : Nat} → Bohm n → Bohm 0
  | 0, b => b
  | _n + 1, b => (Bohm.lam b).bindAll

theorem Bohm.bindAll_weight {n : Nat} (b : Bohm n) : b.bindAll.weight = b.weight + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Bohm.bindAll, ih]
    change b.weight + 1 + n = b.weight + (n + 1)
    omega

theorem Bohm.denote_bindAll {n : Nat} (b : Bohm n) (env : Fin n → Observation.Behavior) :
    Observation.Behavior.applyList (b.bindAll.denote Fin.elim0) (List.ofFn env).reverse =
      b.denote env := by
  induction n with
  | zero =>
    change b.denote Fin.elim0 = b.denote env
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.reverse_cons, Observation.Behavior.applyList_append]
    change Observation.Behavior.app
      (Observation.Behavior.applyList ((Bohm.lam b).bindAll.denote Fin.elim0)
        (List.ofFn (fun i => env i.succ)).reverse) (env 0) = _
    rw [ih, Bohm.denote_lam_apply]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem Bohm.denote_fold_appVar {n : Nat} (b : Bohm n) (vs : List (Fin n))
    (env : Fin n → Observation.Behavior) :
    (vs.foldl Bohm.appVar b).denote env =
      Observation.Behavior.applyList (b.denote env) (vs.map env) := by
  induction vs generalizing b with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldl_cons, ih, Bohm.denote_appVar]
    rfl

def Bohm.etaBody (b : Bohm 0) (n : Nat) : Bohm n :=
  (List.ofFn (fun i : Fin n => i)).reverse.foldl Bohm.appVar (b.rename Fin.elim0)

def Bohm.etaNary (b : Bohm 0) (n : Nat) : Bohm 0 := (b.etaBody n).bindAll

theorem Bohm.denote_etaBody (b : Bohm 0) (n : Nat)
    (env : Fin n → Observation.Behavior) :
    (b.etaBody n).denote env =
      Observation.Behavior.applyList (b.denote Fin.elim0) (List.ofFn env).reverse := by
  rw [Bohm.etaBody, Bohm.denote_fold_appVar, Bohm.denote_rename,
    List.map_reverse, List.map_ofFn]
  have he : (fun i : Fin 0 => env (Fin.elim0 i)) = (Fin.elim0 : Fin 0 → Observation.Behavior) :=
    funext (fun i => Fin.elim0 i)
  rw [he]
  rfl

theorem Bohm.denote_etaNary (b : Bohm 0) (n : Nat) :
    (b.etaNary n).denote Fin.elim0 = b.denote Fin.elim0 := by
  apply le_antisymm
  · apply Observation.Behavior.le_of_applyList_fin n
    intro env
    rw [Bohm.etaNary, Bohm.denote_bindAll, Bohm.denote_etaBody]
  · apply Observation.Behavior.le_of_applyList_fin n
    intro env
    rw [Bohm.etaNary, Bohm.denote_bindAll, Bohm.denote_etaBody]

def etaPending (n : Nat) : List (Fin (n + 1)) :=
  (List.ofFn (fun i : Fin n => i.castSucc)).reverse

theorem etaPending_succ (n : Nat) :
    etaPending (n + 1) = (etaPending n).map Fin.succ ++ [0] := by
  simp only [etaPending, List.ofFn_succ, List.reverse_cons, List.map_reverse,
    List.map_ofFn, Function.comp_def]
  rfl

/-- The closed checker opens all binders with the correct shared variable indices. -/
theorem identityCompare_bindAll (n fuel : Nat) (b : Bohm (n + 1)) :
    identityCompare (fuel + n + 1) b.bindAll =
      etaCompare fuel b (Fin.last n) (etaPending n) := by
  induction n generalizing fuel with
  | zero => rfl
  | succ n ih =>
    have he : fuel + (n + 1) + 1 = (fuel + 1) + n + 1 := by omega
    rw [he, Bohm.bindAll, ih, etaCompare, etaPending_succ]
    rfl

end Hstar
