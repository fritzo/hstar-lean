module

public import Hstar.ADefinable
public import Hstar.PolynomialCasts
public import Hstar.SemiJoin
import Hstar.AApplications
import Hstar.ArgumentMasks
import Hstar.PolynomialErasure
import Hstar.PolynomialRounding

/-!
# Finite A generators for all finite Church polynomial signatures

A signature arity : Fin m → Nat has m constructors, with arity i payload
fields in constructor i. The generator transports all handler answers
through one shared section and retracts the result. It is finite syntax
built only from S, K, J and application. Its raw A cast is a closure and
preserves binary joins, uniformly in the signature, including m = 0.
-/

@[expose] public section

set_option maxRecDepth 4000

namespace Hstar.Polynomial

open Observation (Behavior)
open Observation.Behavior

/-- Scope order: the handlers, source f, section s, retraction r. -/
def generatorBody {m : Nat} (arity : Fin m → Nat) : Expr (Fin (m + 3)) :=
  let r : Expr (Fin (m + 3)) := .var (Fin.last (m + 2))
  let s : Expr (Fin (m + 3)) := .var (Fin.last (m + 1)).castSucc
  let f : Expr (Fin (m + 3)) := .var (Fin.last m).castSucc.castSucc
  let args := (List.ofFn (fun i =>
    .app (postExpr (arity i) s) (.var i.castSucc.castSucc.castSucc))).reverse
  .app r (args.foldl .app f)

def generator {m : Nat} (arity : Fin m → Nat) : Term := (generatorBody arity).abstractAll

def rawTerm {m : Nat} (arity : Fin m → Nat) : Term := .app .aConstructor (generator arity)

def raw {m : Nat} (arity : Fin m → Nat) : Behavior := Algebra.denote (rawTerm arity)

def transport {m : Nat} (arity : Fin m → Nat) (r s : Behavior) : Behavior :=
  app (app (Algebra.denote (generator arity)) r) s

/-- Exact execution equation; the same section s occurs in every handler. -/
theorem generator_apply {m : Nat} (arity : Fin m → Nat) (r s f : Behavior)
    (env : Fin m → Behavior) :
    applyList (app (transport arity r s) f) (List.ofFn env).reverse =
      app r (applyList f (List.ofFn (handlers arity s env)).reverse) := by
  have h := Expr.abstractAll_apply (generatorBody arity)
    (Fin.snoc (Fin.snoc (Fin.snoc env f) s) r)
  rw [reverse_ofFn_snoc, reverse_ofFn_snoc, reverse_ofFn_snoc] at h
  change applyList (app (transport arity r s) f) (List.ofFn env).reverse = _ at h
  rw [generatorBody, Algebra.eval, Expr.eval_foldl_app] at h
  simp only [Algebra.eval, Fin.snoc_last, Fin.snoc_castSucc,
    List.map_reverse, List.map_ofFn, Function.comp_def, eval_postExpr] at h
  exact h

def cast {m : Nat} (arity : Fin m → Nat) : Cast arity where
  raw := raw arity
  transport := transport arity
  transport_apply := generator_apply arity
  head_le_iff := by
    intro f xs z
    exact aConstructor_head_le_iff (Algebra.denote (generator arity)) (f :: xs) z

/-- The exact finite raw term has V t = t for every finite signature. -/
theorem raw_closure {m : Nat} (arity : Fin m → Nat) :
    Observation.Behavior.closure (raw arity) = raw arity := (cast arity).closure

theorem raw_preservesJoin {m : Nat} (arity : Fin m → Nat) : PreservesJoin (raw arity) :=
  (cast arity).preservesJoin_all

theorem raw_extensive {m : Nat} (arity : Fin m → Nat) (f : Behavior) :
    f ≤ app (raw arity) f := (cast arity).extensive f

theorem raw_idempotent {m : Nat} (arity : Fin m → Nat) (f : Behavior) :
    app (raw arity) (app (raw arity) f) = app (raw arity) f := (cast arity).idempotent_all f

/-- The interface determines the raw behavior uniquely; existing concrete
casts with the same signature coincide with the uniform finite generator. -/
theorem Cast.raw_eq {m : Nat} {arity : Fin m → Nat} (c : Cast arity) :
    c.raw = Polynomial.raw arity := by
  have ht (r s : Behavior) : c.transport r s = Polynomial.transport arity r s := by
    apply ext
    intro f
    apply eq_of_applyList_fin m
    intro env
    rw [c.transport_apply, generator_apply]
  apply ext
  intro f
  apply le_antisymm
  · apply (c.le_iff f _).mpr
    intro r s h
    rw [ht]
    exact (cast arity).transport_le h f
  · apply ((cast arity).le_iff f _).mpr
    intro r s h
    change app (Polynomial.transport arity r s) f ≤ app c.raw f
    rw [← ht]
    exact c.transport_le h f

end Hstar.Polynomial
