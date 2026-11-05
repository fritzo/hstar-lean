module

public import Hstar.BohmRenamingTreeProgram
public import Hstar.CertificateTreeOperations
import Hstar.ProjectionNormalizerTreeProgram

/-! # Executable finite eta and identity comparison -/

@[expose] public section

namespace Hstar.TreeCode

def indices {n : Nat} (xs : List (Fin n)) : QuotedTree := list (fun v => nat v.val) xs

def etaInput {n : Nat} (fuel : Nat) (b : Bohm n) (v : Fin n) (xs : List (Fin n)) : QuotedTree :=
  .node (nat 0) (.node (nat fuel) (.node (bohm b) (.node (nat v.val) (indices xs))))

def etaArgsInput {n : Nat} (fuel : Nat) (bs : BohmArgs n) (xs : List (Fin n)) : QuotedTree :=
  .node (nat 1) (.node (nat fuel) (.node (bohmArgs bs) (indices xs)))

def identityInput (fuel : Nat) (b : Bohm 0) : QuotedTree :=
  .node (nat 2) (.node (nat fuel) (bohm b))

end Hstar.TreeCode

namespace Hstar.TreeExpr

def boolAnd {n : Nat} (a b : TreeExpr n) : TreeExpr n := choose a b .leaf

theorem Eval.boolAnd {program : TreeExpr 1} {n : Nat} {env : Fin n → QuotedTree}
    {a b : TreeExpr n} {x y : Bool}
    (ha : Eval program env a (TreeFunction.boolean x)) (hb : Eval program env b (TreeFunction.boolean y)) :
    Eval program env (TreeExpr.boolAnd a b) (TreeFunction.boolean (x && y)) := by
  cases x with
  | false => exact .choose_false ha (.leaf _)
  | true => exact .choose_true ha hb

def indexListSuccProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (.node (.node .leaf (.var 1)) (.recur (.var 0)))

theorem indexListSuccProgram_executes {n : Nat} (xs : List (Fin n)) :
    Eval indexListSuccProgram (fun _ => TreeCode.indices xs) indexListSuccProgram
      (TreeCode.indices (xs.map Fin.succ)) := by
  induction xs with
  | nil => exact .branchLeaf (.var _ _) (.leaf _)
  | cons x xs ih => exact .branchNode (.var _ _) (.node (.node (.leaf _) (.var _ 1)) (.recur (.var _ 0) ih))

def extendIndices {n : Nat} (xs : TreeExpr n) : TreeExpr n :=
  .invoke listAppendProgram (.node (.invoke indexListSuccProgram xs) (.literal (.node .leaf .leaf)))

theorem Eval.extendIndices {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {source : TreeExpr m} {xs : List (Fin n)} (h : Eval program env source (TreeCode.indices xs)) :
    Eval program env (TreeExpr.extendIndices source) (TreeCode.indices (xs.map Fin.succ ++ [0])) :=
  .invoke (.node (.invoke h (indexListSuccProgram_executes xs)) (.literal _ _))
    (listAppendProgram_executes (fun v : Fin (n + 1) => TreeCode.nat v.val) (xs.map Fin.succ) [0])

def shiftNormal {n : Nat} (source : TreeExpr n) : TreeExpr n :=
  .invoke bohmRenamingProgram (.node .leaf (.node (.literal (TreeCode.indexRenaming (.succ .identity))) source))

theorem Eval.shiftNormal {program : TreeExpr 1} {m n : Nat} {env : Fin m → QuotedTree}
    {source : TreeExpr m} {b : Bohm n} (h : Eval program env source (TreeCode.bohm b)) :
    Eval program env (TreeExpr.shiftNormal source) (TreeCode.bohm (b.rename Fin.succ)) :=
  .invoke (.node (.leaf _) (.node (.literal _ _) h))
    (bohmRenamingProgram_executes b (.succ .identity) Fin.succ (fun _ => rfl))

def etaCall {n : Nat} (fuel b v xs : TreeExpr n) : TreeExpr n :=
  .recur (.node (.literal (TreeCode.nat 0)) (.node fuel (.node b (.node v xs))))

def etaArgsCall {n : Nat} (fuel bs xs : TreeExpr n) : TreeExpr n :=
  .recur (.node (.literal (TreeCode.nat 1)) (.node fuel (.node bs xs)))

def identityCall {n : Nat} (fuel b : TreeExpr n) : TreeExpr n :=
  .recur (.node (.literal (TreeCode.nat 2)) (.node fuel b))

def etaDispatch : TreeExpr 5 :=
  let fuel := .var 0
  let b := left (right (.var 2))
  let v := left (right (right (.var 2)))
  let xs := right (right (right (.var 2)))
  let payload := right b
  dispatch (left b)
    [(TreeCode.nat 0, .literal (TreeFunction.boolean true)),
     (TreeCode.nat 1, .leaf),
     (TreeCode.nat 2, boolAnd (etaCall fuel (left payload) v xs) (etaCall fuel (right payload) v xs)),
     (TreeCode.nat 3, etaCall fuel payload (.node .leaf v) (extendIndices xs)),
     (TreeCode.nat 4, etaCall fuel (shiftNormal payload) (.node .leaf v) (extendIndices xs)),
     (TreeCode.nat 5, boolAnd (equal (left payload) v) (etaArgsCall fuel (right payload) xs))]

def etaArgsMode : TreeExpr 3 :=
  .branch (left (right (.var 0)))
    (.branch (right (right (.var 0))) (.literal (TreeFunction.boolean true)) .leaf)
    (.branch (right (right (.var 2))) .leaf
      (boolAnd (etaCall (left (.var 4)) (.var 3) (.var 1) .leaf)
        (etaArgsCall (left (.var 4)) (.var 2) (.var 0))))

def identityDispatch : TreeExpr 5 :=
  let fuel := .var 0
  let b := right (.var 2)
  let payload := right b
  dispatch (left b)
    [(TreeCode.nat 0, .literal (TreeFunction.boolean true)),
     (TreeCode.nat 1, .leaf),
     (TreeCode.nat 2, boolAnd (identityCall fuel (left payload)) (identityCall fuel (right payload))),
     (TreeCode.nat 3, etaCall fuel payload .leaf .leaf),
     (TreeCode.nat 4, etaCall fuel (shiftNormal payload) .leaf .leaf)]

def etaCompareProgram : TreeExpr 1 :=
  .branch (.var 0) .leaf (dispatch (.var 1)
    [(TreeCode.nat 0, .branch (left (.var 0)) .leaf etaDispatch),
     (TreeCode.nat 1, etaArgsMode),
     (TreeCode.nat 2, .branch (left (.var 0)) .leaf identityDispatch)])

theorem Eval.etaCall {m n : Nat} {env : Fin m → QuotedTree}
    {fuel body indexExpr args : TreeExpr m} {k : Nat} {b : Bohm n} {v : Fin n} {xs : List (Fin n)} {value : QuotedTree}
    (hf : Eval etaCompareProgram env fuel (TreeCode.nat k)) (hb : Eval etaCompareProgram env body (TreeCode.bohm b))
    (hv : Eval etaCompareProgram env indexExpr (TreeCode.nat v.val)) (hx : Eval etaCompareProgram env args (TreeCode.indices xs))
    (h : Eval etaCompareProgram (fun _ => TreeCode.etaInput k b v xs) etaCompareProgram value) :
    Eval etaCompareProgram env (TreeExpr.etaCall fuel body indexExpr args) value :=
  .recur (.node (.literal _ _) (.node hf (.node hb (.node hv hx)))) h

theorem Eval.etaArgsCall {m n : Nat} {env : Fin m → QuotedTree}
    {fuel body args : TreeExpr m} {k : Nat} {bs : BohmArgs n} {xs : List (Fin n)} {value : QuotedTree}
    (hf : Eval etaCompareProgram env fuel (TreeCode.nat k)) (hb : Eval etaCompareProgram env body (TreeCode.bohmArgs bs))
    (hx : Eval etaCompareProgram env args (TreeCode.indices xs))
    (h : Eval etaCompareProgram (fun _ => TreeCode.etaArgsInput k bs xs) etaCompareProgram value) :
    Eval etaCompareProgram env (TreeExpr.etaArgsCall fuel body args) value :=
  .recur (.node (.literal _ _) (.node hf (.node hb hx))) h

theorem Eval.identityCall {m : Nat} {env : Fin m → QuotedTree}
    {fuel body : TreeExpr m} {k : Nat} {b : Bohm 0} {value : QuotedTree}
    (hf : Eval etaCompareProgram env fuel (TreeCode.nat k)) (hb : Eval etaCompareProgram env body (TreeCode.bohm b))
    (h : Eval etaCompareProgram (fun _ => TreeCode.identityInput k b) etaCompareProgram value) :
    Eval etaCompareProgram env (TreeExpr.identityCall fuel body) value :=
  .recur (.node (.literal _ _) (.node hf hb)) h

def EtaExec (fuel : Nat) : Prop := ∀ {n : Nat} (b : Bohm n) (v : Fin n) (xs : List (Fin n)),
  Eval etaCompareProgram (fun _ => TreeCode.etaInput fuel b v xs) etaCompareProgram
    (TreeFunction.boolean (etaCompare fuel b v xs))

def EtaArgsExec (fuel : Nat) : Prop := ∀ {n : Nat} (bs : BohmArgs n) (xs : List (Fin n)),
  Eval etaCompareProgram (fun _ => TreeCode.etaArgsInput fuel bs xs) etaCompareProgram
    (TreeFunction.boolean (bs.test (fun b v => etaCompare fuel b v []) xs))

theorem etaArgs_executes_of (fuel : Nat) (he : EtaExec fuel) {n : Nat} (bs : BohmArgs n) (xs : List (Fin n)) :
    Eval etaCompareProgram (fun _ => TreeCode.etaArgsInput fuel bs xs) etaCompareProgram
      (TreeFunction.boolean (bs.test (fun b v => etaCompare fuel b v []) xs)) := by
  induction xs generalizing bs with
  | nil =>
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    cases bs with
    | nil =>
      exact .branchLeaf (.first (.second (.var _ 0)))
        (.branchLeaf (.second (.second (.var _ 0))) (.literal _ _))
    | cons b bs =>
      exact .branchNode (.first (.second (.var _ 0)))
        (.branchLeaf (.second (.second (.var _ 2))) (.leaf _))
  | cons x xs ih =>
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    cases bs with
    | nil =>
      exact .branchLeaf (.first (.second (.var _ 0)))
        (.branchNode (.second (.second (.var _ 0))) (.leaf _))
    | cons b bs =>
      apply Eval.branchNode (.first (.second (.var _ 0)))
      apply Eval.branchNode (.second (.second (.var _ 2)))
      exact .boolAnd (.etaCall (.first (.var _ 4)) (.var _ 3) (.var _ 1) (.leaf _) (he b x []))
        (.etaArgsCall (.first (.var _ 4)) (.var _ 2) (.var _ 0) (ih bs))

theorem etaCompareProgram_executes (fuel : Nat) : EtaExec fuel := by
  induction fuel with
  | zero =>
    intro n b v xs
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .branchLeaf (.first (.var _ 0)) (.leaf _)
  | succ fuel ih =>
    intro n b v xs
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.branchNode (.first (.var _ 0))
    let env : Fin 5 → QuotedTree := Fin.cases (TreeCode.nat fuel) (Fin.cases .leaf
      (TreeCode.projectionStateEnv 0 (.node (TreeCode.nat (fuel + 1))
        (.node (TreeCode.bohm b) (.node (TreeCode.nat v.val) (TreeCode.indices xs))))))
    have hf : Eval etaCompareProgram env (.var 0) (TreeCode.nat fuel) := .var _ _
    have hb : Eval etaCompareProgram env (left (right (.var 2))) (TreeCode.bohm b) := .first (.second (.var _ 2))
    have hv : Eval etaCompareProgram env (left (right (right (.var 2)))) (TreeCode.nat v.val) := .first (.second (.second (.var _ 2)))
    have hx : Eval etaCompareProgram env (right (right (right (.var 2)))) (TreeCode.indices xs) := .second (.second (.second (.var _ 2)))
    cases b with
    | bot => exact Eval.dispatch_lookup (.first hb) (by rfl) (.literal _ _)
    | top => exact Eval.dispatch_lookup (.first hb) (by rfl) (.leaf _)
    | join a b =>
      apply Eval.dispatch_lookup (.first hb) (by rfl)
      exact .boolAnd (.etaCall hf (.first (.second hb)) hv hx (ih a v xs))
        (.etaCall hf (.second (.second hb)) hv hx (ih b v xs))
    | lam b =>
      apply Eval.dispatch_lookup (.first hb) (by rfl)
      exact .etaCall (v := v.succ) hf (.second hb) (.node (.leaf _) hv) (.extendIndices hx)
        (ih b v.succ (xs.map Fin.succ ++ [0]))
    | kon b =>
      apply Eval.dispatch_lookup (.first hb) (by rfl)
      exact .etaCall (v := v.succ) hf (.shiftNormal (.second hb)) (.node (.leaf _) hv) (.extendIndices hx)
        (ih (b.rename Fin.succ) v.succ (xs.map Fin.succ ++ [0]))
    | head w bs =>
      apply Eval.dispatch_lookup (.first hb) (by rfl)
      change Eval _ _ _ (TreeFunction.boolean ((w == v) && bs.test (fun b i => etaCompare fuel b i []) xs))
      rw [← TreeCode.nat_fin_beq w v]
      exact .boolAnd (.equal (.first (.second hb)) hv)
        (.etaArgsCall hf (.second (.second hb)) hx (etaArgs_executes_of fuel ih bs xs))

theorem identityCompareProgram_executes (fuel : Nat) (b : Bohm 0) :
    Eval etaCompareProgram (fun _ => TreeCode.identityInput fuel b) etaCompareProgram
      (TreeFunction.boolean (identityCompare fuel b)) := by
  induction fuel generalizing b with
  | zero =>
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    exact .branchLeaf (.first (.var _ 0)) (.leaf _)
  | succ fuel ih =>
    apply Eval.branchNode (.var _ _)
    apply Eval.dispatch_lookup (.var _ _) (by rfl)
    apply Eval.branchNode (.first (.var _ 0))
    let env : Fin 5 → QuotedTree := Fin.cases (TreeCode.nat fuel) (Fin.cases .leaf
      (TreeCode.projectionStateEnv 2 (.node (TreeCode.nat (fuel + 1)) (TreeCode.bohm b))))
    have hf : Eval etaCompareProgram env (.var 0) (TreeCode.nat fuel) := .var _ _
    have hb : Eval etaCompareProgram env (right (.var 2)) (TreeCode.bohm b) := .second (.var _ 2)
    cases b with
    | bot => exact Eval.dispatch_lookup (.first hb) (by rfl) (.literal _ _)
    | top => exact Eval.dispatch_lookup (.first hb) (by rfl) (.leaf _)
    | join a b =>
      apply Eval.dispatch_lookup (.first hb) (by rfl)
      exact .boolAnd (.identityCall hf (.first (.second hb)) (ih a))
        (.identityCall hf (.second (.second hb)) (ih b))
    | lam b =>
      apply Eval.dispatch_lookup (.first hb) (by rfl)
      exact .etaCall (v := 0) hf (.second hb) (.leaf _) (.leaf _) (etaCompareProgram_executes fuel b 0 [])
    | kon b =>
      apply Eval.dispatch_lookup (.first hb) (by rfl)
      have hr : b.rename (m := 1) Fin.elim0 = b.rename Fin.succ := congrArg b.rename (funext (fun v => Fin.elim0 v))
      change Eval _ _ _ (TreeFunction.boolean (etaCompare fuel (b.rename (m := 1) Fin.elim0) 0 []))
      rw [hr]
      exact .etaCall (v := 0) hf (.shiftNormal (.second hb)) (.leaf _) (.leaf _)
        (etaCompareProgram_executes fuel (b.rename Fin.succ) 0 [])
    | head v _ => exact Fin.elim0 v

end Hstar.TreeExpr
