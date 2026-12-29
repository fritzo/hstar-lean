module

public import Hstar.Oracle.QueryCalculus

/-! # Direct proof translation with two choices of comprehension

The compiler works over arbitrary program and query sorts. It uses
equations for substitution and two definitions by iteration. Neither
standard arithmetic truth nor a semantic validity predicate occurs in
the translation.
-/

@[expose] public section
namespace Hstar.Observation.Completion.Reflection
open Power (Base Ctx Pred Var)
open Power.Base
open Shallow

variable {U W : Type} {domain : Option U} {b : Basis U domain} {r : U}
variable (L : Language b W) (it : Iterates b r) {Γ : Ctx}

def datumVar : {Δ : Ctx} → (i : Var Δ num) → Datum b r Δ (proj b i)
  | _, .here => .here
  | _, .there j => .skip (datumVar j)

def fieldProj : {Δ : Ctx} → {t : Base} → (i : Var Δ t) → Field b (proj b i)
  | _, _, .here => .hd
  | _, _, .there j => .tail (fieldProj j)

def Iterates.add (h : Iterates b r) : Binary b r b.add :=
  h.first.symm ▸ (show Binary b r (b.foldWith r b.i (b.dot b.k b.inr)) from .iterate .ignore)

def Iterates.mul (h : Iterates b r) : Binary b r b.mul :=
  h.second.symm ▸ (show Binary b r (b.foldWith r (b.ap b.k b.zero) b.add) from .start h.add)

def datumTerm (it : Iterates b r) : (a : Power.Term Γ num) → Datum b r Γ (transNum b a)
  | .var i => by rw [transNum]; exact datumVar i
  | .zero => by rw [transNum]; exact .seed
  | .succ a => by rw [transNum]; exact .next (datumTerm it a)
  | .add a c => by
    rw [transNum, Basis.addT]
    exact .binary it.add (datumTerm it a) (datumTerm it c)
  | .mul a c => by
    rw [transNum, Basis.mulT]
    exact .binary it.mul (datumTerm it a) (datumTerm it c)

namespace Language

/-- Relation tables of all arities suffice. Set parameters remain in
the fixed environment as numerical quantifiers add table coordinates. -/
def tabulate (it : Iterates b r) {n : ℕ} {Δ : Ctx} (p : Pred Δ) (e : Δ = List.replicate n num ++ Γ)
    (ha : Power.arith p = true) : Table L r Γ n (L.translate p) true := by
  match p with
  | .eq a c =>
    subst Δ
    rw [translate]
    exact .flip (.compare (datumTerm it a) (datumTerm it c))
  | .mem a (.var i) =>
    subst Δ
    rw [translate]
    exact .test (fieldProj i) (datumTerm it a)
  | .mem _ (.name _) => simp [Power.arith] at ha
  | .bot => rw [translate]; exact .empty
  | .meet p q =>
    rw [Power.arith, Bool.and_eq_true] at ha
    rw [translate]
    exact .both (tabulate it p e ha.1) (tabulate it q e ha.2)
  | .imp p q =>
    rw [Power.arith, Bool.and_eq_true] at ha
    rw [translate]
    exact .flip (.refute (tabulate it p e ha.1) (.flip (tabulate it q e ha.2)))
  | .all num p =>
    rw [translate]
    rw [Power.arith] at ha
    exact .scan (tabulate it p (by rw [List.replicate_succ, List.cons_append, e]) ha)
  | .all sets _ => simp [Power.arith] at ha
termination_by sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals omega

variable {A : Ctx → W → Type}

def addSeed (it : Iterates b r) (x : U) :
    Proof L r A Γ (L.eq (b.addT x b.zeroT) x) := by
  have h : Proof L r A Γ (L.eq (b.bin (b.foldWith r b.i (b.dot b.k b.inr)) x b.zeroT)
      (b.dot b.i x)) := .foldSeed _ _ _
  rw [b.left, ← it.first] at h
  exact h

def addNext (it : Iterates b r) (x y : U) :
    Proof L r A Γ (L.eq (b.addT x (b.succT y)) (b.succT (b.addT x y))) := by
  have h := Proof.foldNext (L := L) (r := r) (A := A) (Γ := Γ) b.i (b.dot b.k b.inr) x y
  have e (u v) : b.bin (b.dot b.k b.inr) u v = b.succT u := by
    rw [Basis.bin, b.assoc, it.drop]
    rfl
  rw [← it.first, e] at h
  exact h

def mulSeed (it : Iterates b r) (x : U) :
    Proof L r A Γ (L.eq (b.mulT x b.zeroT) b.zeroT) := by
  have h := Proof.foldSeed (L := L) (r := r) (A := A) (Γ := Γ) (b.ap b.k b.zero) b.add x
  rw [← it.second, b.constant] at h
  exact h

def mulNext (it : Iterates b r) (x y : U) :
    Proof L r A Γ (L.eq (b.mulT x (b.succT y)) (b.addT (b.mulT x y) x)) := by
  have h := Proof.foldNext (L := L) (r := r) (A := A) (Γ := Γ) (b.ap b.k b.zero) b.add x y
  rw [← it.second] at h
  exact h

/-- The sole policy-specific input is how to authorize the table behind
each source comprehension instance. -/
def compile (it : Iterates b r) {l : Power.Scope}
    (permit : ∀ {Δ : Ctx} (a : Pred (num :: Δ)), Power.Allowed l a → A Δ (L.translate a))
    {Δ : Ctx} {p : Pred Δ} : Power.Deriv l p → Proof L r A Δ (L.translate p)
  | .k _ _ => by simp only [translate]; exact .k _ _
  | .dist _ _ _ => by simp only [translate]; exact .dist _ _ _
  | .dne _ => by simp only [Power.neg, translate]; exact .dne _
  | .pair _ _ => by simp only [translate]; exact .pair _ _
  | .left _ _ => by simp only [translate]; exact .left _ _
  | .right _ _ => by simp only [translate]; exact .right _ _
  | .mp f a => by
    have h := compile it permit f
    rw [translate] at h
    exact .mp h (compile it permit a)
  | .instN p a => by
    rw [translate, translate, Power.atTerm, L.translate_sub (matchesSub_plugNum b a)]
    exact .inst _ (datumTerm it a)
  | .instS p i => by
    rw [translate, translate, Power.atTerm, L.translate_sub (matchesSub_plugSet b i)]
    exact .inst _ ()
  | .distAll _ _ => by simp only [translate]; exact .distribute _ _ _
  | .vac s p => by
    rw [translate, translate, Power.wk, L.translate_ren (matchesRen_wk b s)]
    exact .vac _ _
  | .generalize d => by rw [translate]; exact .gen (compile it permit d)
  | .eqRefl _ => by rw [translate]; exact .refl _
  | .replace a c p => by
    simp only [translate, Power.atTerm, L.translate_sub (matchesSub_plugNum b a),
      L.translate_sub (matchesSub_plugNum b c)]
    exact .replace _ _ _
  | .disjoint _ => by simp only [Power.neg, translate, transNum]; exact .apart _
  | .injective _ _ => by simp only [translate, transNum]; exact .cancel _ _
  | .addZ _ => by simp only [translate, transNum]; exact L.addSeed it _
  | .addS _ _ => by simp only [translate, transNum]; exact L.addNext it _ _
  | .mulZ _ => by simp only [translate, transNum]; exact L.mulSeed it _
  | .mulS _ _ => by simp only [translate, transNum]; exact L.mulNext it _ _
  | .extra (.induct i) => by rw [L.translate_induct]; exact .induct _
  | .extra (.collect a h) => by rw [L.translate_collect]; exact .collect (permit a h)

def arithmetic (it : Iterates b r) {p : Pred Γ} (d : Power.Deriv .arithmetic p) :
    Proof L r (ByTable L r) Γ (L.translate p) :=
  L.compile (l := .arithmetic) (A := ByTable L r) it (fun a h => L.tabulate it a rfl h) d

def full (it : Iterates b r) {p : Pred Γ} (d : Power.Deriv .full p) :
    Proof L r Unrestricted Γ (L.translate p) :=
  L.compile it (fun _ _ => ()) d

end Language
end Hstar.Observation.Completion.Reflection
