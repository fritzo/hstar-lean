module

public import Hstar.Oracle.SourceArithmetic
public import Hstar.Oracle.SourceEncoding

/-! # Translating natural deduction into Hilbert proofs

Each source axiom has a finite proof and each inference acts on proofs.
The translation allows both undischarged assumptions and free variables.
-/

@[expose] public section
namespace Hstar.Power.Source
open Base
variable {Γ : Ctx} {p : Formula Γ}

def encodeInduction (i : Var Γ sets) : From [] (induction i).encode := by
  let X : Term Γ sets := .var i
  refine .intro (.apply (.apply (.lift (.extra (.induct i))) (.left .here)) ?_)
  refine .generalize (.intro ?_)
  refine .rewriteN (.mem head (wk num (wk num X))) (.symm (.nextEq head)) ?_
  exact
    .apply (.instN (b := .imp (extn (wk num X)) (.mem (next head) (wk num (wk num X))))
      (.weak (.right .here)) head) .here

theorem encode_collect (b : Formula (num :: Γ)) :
    (collect b).encode = comprehension b.encode := by
  simp only [collect, Formula.encode, Formula.encode_rename]
  rfl

theorem ren_comprehension {Δ : Ctx} (r : Ren Γ Δ) (b : Pred (num :: Γ)) :
    ren r (comprehension b) = comprehension (ren (upRen num r) b) := by
  have h : (fun {_} i => upRen num (upRen sets r)
      (upRen num (fun j => .there j) i) : Ren (num :: Γ) (num :: sets :: Δ)) =
      (fun {_} i => upRen num (fun j => .there j) (upRen num r i)) := by
    funext s i
    cases i <;> rfl
  simp only [comprehension, describes, someOf, iffOf, neg, extn, wk, head,
    ren, ren_ren, h]
  rfl

/-- Prove an axiom body at any placement of its free variables. -/
def Axiom.translate {Γ Δ : Ctx} {p : Formula Γ} (a : Axiom p) (r : Ren Γ Δ) :
    From [] (ren r p.encode) := by
  cases a with
  | nonzero => exact .nextZero (.var (r .here))
  | injective => exact .nextInjective (.var (r (.there .here))) (.var (r .here))
  | addZero => exact .lift (.addZ (.var (r .here)))
  | addNext => exact .addNext (.var (r (.there .here))) (.var (r .here))
  | mulZero => exact .lift (.mulZ (.var (r .here)))
  | mulNext => exact .mulNext (.var (r (.there .here))) (.var (r .here))
  | ltZero => exact .lessZero (.var (r .here))
  | ltNext => exact .lessNext (.var (r (.there .here))) (.var (r .here))
  | induct => exact encodeInduction (r .here)
  | comprehend b =>
    rw [encode_collect, ren_comprehension]
    exact .lift (.extra (.collect _ trivial))

def closeUnder : {Γ : Ctx} → (p : Formula Γ) →
    (∀ {Δ : Ctx} (r : Ren Γ Δ), From [] (ren r p.encode)) →
    ∀ {Δ : Ctx} (r : Ren [] Δ), From [] (ren r p.close.encode)
  | [], _, d, _, r => d r
  | s :: Γ, p, d, Δ, r =>
    @closeUnder Γ (.all s p) (fun {_} f => .generalize (d (upRen s f))) Δ r

def Axiom.compile (a : Axiom p) (Δ : Ctx) : From [] (p.close.rename (emptyRen Δ)).encode := by
  rw [Formula.encode_rename]
  exact closeUnder p (fun r => a.translate r) _

variable {s : Base} {l : List (Pred Γ)}

def specialize (b : Formula (s :: Γ)) (a : Object Γ s)
    (d : From l (.all s b.encode)) : From l (b.fill a).encode := by
  rw [Formula.encode_fill]
  cases s with
  | num => exact d.instN a.encode
  | sets => cases a with | var i => exact d.instS i

def witness (b : Formula (s :: Γ)) (a : Object Γ s)
    (d : From l (b.fill a).encode) : From l (someOf s b.encode) := by
  rw [Formula.encode_fill] at d
  cases s with
  | num => exact .witnessN a.encode d
  | sets => cases a with | var i => exact .witnessS i d

def Proof.translate {Γ : Ctx} {l : List (Formula Γ)} {p : Formula Γ} :
    Proof l p → From (l.map Formula.encode) p.encode
  | .ax a => a.compile _
  | .hyp => .here
  | .weak d => .weak d.translate
  | .impI d => .intro d.translate
  | .impE d e => .apply d.translate e.translate
  | .negI d e => .intro (.apply e.translate d.translate)
  | .negE d e => .exFalso (.apply e.translate d.translate)
  | .dne d => .apply (.lift (.dne _)) d.translate
  | .andI d e => .both d.translate e.translate
  | .andL d => .left d.translate
  | .andR d => .right d.translate
  | .orL d => .orLeft d.translate
  | .orR d => .orRight d.translate
  | .orE d e f => .orElim d.translate e.translate f.translate
  | .iffI d e => .both (.intro d.translate) (.intro e.translate)
  | .iffL d => .left d.translate
  | .iffR d => .right d.translate
  | .allI d => by
    have u := d.translate
    rw [map_encode_shift] at u
    exact .generalize u
  | .allE (b := b) a d => specialize b a d.translate
  | .exI (b := b) a d => witness b a d.translate
  | .exE d e => by
    have u := e.translate
    rw [List.map_cons, map_encode_shift, Formula.encode_shift] at u
    exact .elimSome d.translate u
  | .refl a => .lift (.eqRefl a.encode)
  | .subst b d e => by
    have u := e.translate
    rw [Formula.encode_fill] at u ⊢
    exact .rewriteN b.encode (.symm d.translate) u

/-- A derivation with arbitrary parameters and no undischarged hypotheses. -/
def Proof.compile (d : Proof [] p) : Deriv .full p.encode := d.translate

theorem Proof.sound (d : Proof [] p) (ρ : Env Γ) : p.trueAt ρ :=
  (p.meaning ρ).mp (Deriv.sound d.compile ρ)

end Hstar.Power.Source
