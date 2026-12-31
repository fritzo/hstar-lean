import Hstar.KernelRun.Reflection
import Hstar.KernelRun.Uniform

/-! Check closed proofs and negative controls on the verified tree machine. -/

open Hstar Hstar.KernelRun Hstar.KernelRun.Horn Hstar.KernelRun.Native
open Hstar.Observation.Completion.Reflection.Work (Claim)
local infixl:70 " ▹ " => Term.app

def tape (xs : List (Nat × List Term)) (tail : QuotedTree := .leaf) : QuotedTree :=
  xs.foldr (fun (i,l) w => push i (l.foldr (fun a d => .node (code a) d) .leaf) w) tail

def testProof (g : Claim) (w : QuotedTree) : Bool :=
  let m := checker (compile head)
  m.loop.run 50000 (Reg.get (.node (evidence g) w) m.init)

def reflIdentity (x : Term) : QuotedTree :=
  tape [(4,[.identity ▹ x,.k ▹ x ▹ (.k ▹ x),x]),(20,[.k,.k,x]),(21,[x,.k ▹ x])]

def separate (x : Term) : QuotedTree :=
  let a := Term.top
  let b := Term.bottom
  let f := Term.k ▹ a
  let g := Term.k ▹ b
  tape [(23,[f,g,x]),(7,[a,b,f ▹ x,g ▹ x]),(24,[]),
    (3,[f ▹ x,a]),(21,[a,x]),(3,[g ▹ x,b]),(21,[b,x])] (push 0 (fact (.le f g)) .leaf)

#eval show IO Unit from do
  let x := Term.j
  let h := reflIdentity x
  let k := separate x
  let a := Claim.eq (.identity ▹ x) x
  let b := Claim.nle (.k ▹ Term.top) (.k ▹ Term.bottom)
  unless testProof a h do throw (IO.userError "identity proof failed")
  unless testProof b k do throw (IO.userError "contrapositive proof failed")
  for (p,w) in [(a,k),(b,h),(a,.leaf),(a,.node .leaf h),(b,.node .leaf k),
      (.eq (.identity ▹ x) .s,h),(.nle (.k ▹ Term.bottom) (.k ▹ Term.top),k)] do
    if testProof p w then throw (IO.userError "unexpected acceptance")
  IO.println s!"{(compile head).length} compiled rules, 2 proofs, 7 rejections"
  IO.println s!"proof tree bits: {(Wire.bits h).length}, {(Wire.bits k).length}"
