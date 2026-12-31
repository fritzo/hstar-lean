module

public import Hstar.KernelRun.Hosting
public import Hstar.KernelRun.Certificates

/-! # Open equations and negative order proved by the compiled checker -/

@[expose] public section
namespace Hstar.KernelRun

open Observation.Completion.Reflection.Work
open Horn
local infixl:70 " ▹ " => Term.app

namespace Native


namespace Examples

local notation "X" => Expr.var (0 : Nat)
local notation "Y" => Expr.var (1 : Nat)
local notation "Z" => Expr.var (2 : Nat)
local infixl:70 " ⋆ " => Expr.app

def identity : Law := ⟨[],.eq (.const .identity ⋆ X) X⟩

def identityProof : QuotedTree :=
  let x := param 0
  let k := code .k
  let a := applyCode k x
  trace [(4,[applyCode (code .identity) x,applyCode a a,x]), (20,[k,k,x]), (21,[x,a])]

theorem identity_verified : validate head identity.plans [identityProof] = true := by decide

theorem identity_safe : Signed.Conservative KernelQuote.Head.rules [identity.family] :=
  admit_rule identity_verified

/-- Pointwise failure at one argument separates two functions. -/
def separate : Law := ⟨[.nle (X ⋆ Z) (Y ⋆ Z)],.nle X Y⟩

def both : List QuotedTree :=
  let a := param 0
  let b := param 1
  let z := param 2
  let p := binary 1 a b
  [push 23 (.node a (.node b (.node z .leaf))) (push 32 .leaf (push 0 p .leaf)),
   trace [(22,[a,b,z]),(32,[])]]

theorem separate_verified : validate head separate.plans both = true := by decide

theorem separate_safe : Signed.Conservative KernelQuote.Head.rules [separate.family] :=
  admit_rule separate_verified

theorem incomplete_rejected : validate head separate.plans (both.take 1) = false := by decide

theorem incorrect_rejected : validate head identity.plans [.leaf] = false := by decide

end Examples
end Native

end Hstar.KernelRun
