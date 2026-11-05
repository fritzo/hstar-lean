module

public import Hstar.BohmRename
import Hstar.BohmStrictness
import Hstar.EtaProjections

/-!
# Finite certificates for normal-order computation

Certificates are data, not a semantic normalization oracle. A certificate
contains the complete finite computation, including bodies under binders
and every argument of a neutral head. Joins retain both branches. These
certificates are intended for transporting normalization through finite
eta cuts; no general termination theorem is assumed.
-/

@[expose] public section

namespace Hstar

mutual

inductive NormalComputation : {n : Nat} → LambdaKappa n → List (LambdaKappa n) → Bohm n → Type where
  | bot {n : Nat} (args : List (LambdaKappa n)) : NormalComputation .bot args .bot
  | top {n : Nat} (args : List (LambdaKappa n)) : NormalComputation .top args .top
  | var {n : Nat} (v : Fin n) {args : List (LambdaKappa n)} {bs : BohmArgs n} :
      NormalComputations args bs → NormalComputation (.var v) args (.head v bs)
  | app {n : Nat} {f x : LambdaKappa n} {args : List (LambdaKappa n)} {b : Bohm n} :
      NormalComputation f (x :: args) b → NormalComputation (.app f x) args b
  | lam {n : Nat} {body : LambdaKappa (n + 1)} {b : Bohm (n + 1)} :
      NormalComputation body [] b → NormalComputation (.lam body) [] (.lam b)
  | beta {n : Nat} {body : LambdaKappa (n + 1)} {x : LambdaKappa n}
      {args : List (LambdaKappa n)} {b : Bohm n} :
      NormalComputation (body.substZero x) args b → NormalComputation (.lam body) (x :: args) b
  | kon {n : Nat} {body : LambdaKappa n} {b : Bohm n} :
      NormalComputation body [] b → NormalComputation (.kon body) [] (.kon b)
  | drop {n : Nat} {body x : LambdaKappa n} {args : List (LambdaKappa n)} {b : Bohm n} :
      NormalComputation body args b → NormalComputation (.kon body) (x :: args) b
  | join {n : Nat} {f g : LambdaKappa n} {args : List (LambdaKappa n)} {a b : Bohm n} :
      NormalComputation f args a → NormalComputation g args b →
        NormalComputation (.join f g) args (.join a b)

inductive NormalComputations : {n : Nat} → List (LambdaKappa n) → BohmArgs n → Type where
  | nil {n : Nat} : NormalComputations ([] : List (LambdaKappa n)) .nil
  | cons {n : Nat} {t : LambdaKappa n} {args : List (LambdaKappa n)} {b : Bohm n} {bs : BohmArgs n} :
      NormalComputation t [] b → NormalComputations args bs → NormalComputations (t :: args) (.cons b bs)

end

open Observation (Behavior)

mutual

theorem NormalComputation.sound {n : Nat} {t : LambdaKappa n} {args : List (LambdaKappa n)}
    {b : Bohm n} (h : NormalComputation t args b) : ∀ env : Fin n → Behavior,
    b.denote env = Observation.Behavior.applyList (t.denote env) (args.map (LambdaKappa.denote env)) :=
  match h with
  | .bot _ => fun env => by
    rw [Bohm.denote_bot]
    change (⊥ : Behavior) = Observation.Behavior.applyList (Algebra.denote .bottom) _
    rw [Observation.Behavior.denote_bottom, Observation.Behavior.applyList_bot]
  | .top _ => fun env => by
    rw [Bohm.denote_top]
    change (⊤ : Behavior) = Observation.Behavior.applyList (Algebra.denote .top) _
    rw [Observation.Behavior.denote_top, Observation.Behavior.applyList_top]
  | .var v hs => fun env => by
    rw [Bohm.denote_head_values, ← NormalComputations.sound hs env]
    rfl
  | .app h => fun env => NormalComputation.sound h env
  | .lam h => fun env => by
    apply Observation.Behavior.ext
    intro x
    change Observation.Behavior.app ((Bohm.lam _).denote env) x =
      Observation.Behavior.app ((LambdaKappa.lam _).denote env) x
    rw [Bohm.denote_lam_apply, LambdaKappa.denote_lam_apply]
    exact NormalComputation.sound h (Fin.cases x env)
  | .beta h => fun env => by
    have he := NormalComputation.sound h env
    rw [← LambdaKappa.denote_beta env] at he
    exact he
  | .kon h => fun env => by
    apply Observation.Behavior.ext
    intro x
    change Observation.Behavior.app ((Bohm.kon _).denote env) x =
      Observation.Behavior.app ((LambdaKappa.kon _).denote env) x
    rw [Bohm.denote_kon_apply, LambdaKappa.denote_kon_apply]
    exact NormalComputation.sound h env
  | @NormalComputation.drop k body x rest b h => fun env => by
    change b.denote env = Observation.Behavior.applyList
      (Observation.Behavior.app ((LambdaKappa.kon body).denote env) (x.denote env)) _
    rw [LambdaKappa.denote_kon_apply]
    exact NormalComputation.sound h env
  | .join hf hg => fun env => by
    rw [Bohm.denote_join, NormalComputation.sound hf env, NormalComputation.sound hg env,
      LambdaKappa.denote_join, Observation.Behavior.applyList_sup]

theorem NormalComputations.sound {n : Nat} {args : List (LambdaKappa n)} {bs : BohmArgs n}
    (h : NormalComputations args bs) : ∀ env : Fin n → Behavior,
    args.map (LambdaKappa.denote env) = bs.values env :=
  match h with
  | .nil => fun _ => rfl
  | .cons h hs => fun env =>
    congrArg₂ List.cons (NormalComputation.sound h env).symm (NormalComputations.sound hs env)

end

def NormalComputation.apps {n : Nat} (xs : List (LambdaKappa n))
    {f : LambdaKappa n} {rest : List (LambdaKappa n)} {b : Bohm n}
    (h : NormalComputation f (xs ++ rest) b) :
    NormalComputation (xs.foldl LambdaKappa.app f) rest b :=
  match xs with
  | [] => h
  | x :: xs => NormalComputation.apps xs (f := .app f x) (.app h)

mutual

def Bohm.normalComputation {n : Nat} (b : Bohm n) : NormalComputation b.toLambda [] b :=
  match b with
  | .bot => .bot []
  | .top => .top []
  | .join a b => .join a.normalComputation b.normalComputation
  | .lam b => .lam b.normalComputation
  | .kon b => .kon b.normalComputation
  | .head v args => NormalComputation.apps args.toList (by
      simpa only [List.append_nil] using NormalComputation.var v args.normalComputations)

def BohmArgs.normalComputations {n : Nat} (bs : BohmArgs n) : NormalComputations bs.toList bs :=
  match bs with
  | .nil => .nil
  | .cons b bs => .cons b.normalComputation bs.normalComputations

end

end Hstar
