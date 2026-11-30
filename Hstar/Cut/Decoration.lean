module

public import Hstar.Cut.Program
public import Hstar.ProjectionComposition

/-!
# Successive finite projection refinements

A decoration may add projection nodes at any source node, including around
an existing projection. Composition retains their finite syntax rather
than expanding projection implementations into lambda terms.
-/

@[expose] public section

namespace Hstar

mutual

inductive CutDecoration : {n : Nat} → CutProgram n → CutProgram n → Type where
  | var {n : Nat} (v : Fin n) : CutDecoration (.var v) (.var v)
  | bot {n : Nat} : CutDecoration (.bot : CutProgram n) .bot
  | top {n : Nat} : CutDecoration (.top : CutProgram n) .top
  | app {n : Nat} {f g x y : CutProgram n} :
      CutDecoration f g → CutDecoration x y → CutDecoration (.app f x) (.app g y)
  | join {n : Nat} {f g x y : CutProgram n} :
      CutDecoration f g → CutDecoration x y → CutDecoration (.join f x) (.join g y)
  | lam {n : Nat} {b c : CutProgram (n + 1)} :
      CutDecoration b c → CutDecoration (.lam b) (.lam c)
  | kon {n : Nat} {b c : CutProgram n} : CutDecoration b c → CutDecoration (.kon b) (.kon c)
  | cut {n : Nat} (p : EtaProjection) {b c : CutProgram n} :
      CutDecoration b c → CutDecoration (.cut p b) (.cut p c)
  | mask {n : Nat} (p : EtaProjection) {b c : CutProgram n} :
      CutDecoration b c → CutDecoration b (.cut p c)

/-- The outer native node, after removing newly inserted root masks. -/
inductive NativeCutDecoration : {n : Nat} → CutProgram n → CutProgram n → Type where
  | var {n : Nat} (v : Fin n) : NativeCutDecoration (.var v) (.var v)
  | bot {n : Nat} : NativeCutDecoration (.bot : CutProgram n) .bot
  | top {n : Nat} : NativeCutDecoration (.top : CutProgram n) .top
  | app {n : Nat} {f g x y : CutProgram n} :
      CutDecoration f g → CutDecoration x y → NativeCutDecoration (.app f x) (.app g y)
  | join {n : Nat} {f g x y : CutProgram n} :
      CutDecoration f g → CutDecoration x y → NativeCutDecoration (.join f x) (.join g y)
  | lam {n : Nat} {b c : CutProgram (n + 1)} :
      CutDecoration b c → NativeCutDecoration (.lam b) (.lam c)
  | kon {n : Nat} {b c : CutProgram n} : CutDecoration b c → NativeCutDecoration (.kon b) (.kon c)
  | cut {n : Nat} (p : EtaProjection) {b c : CutProgram n} :
      CutDecoration b c → NativeCutDecoration (.cut p b) (.cut p c)

end

namespace CutDecoration

def refl {n : Nat} (t : CutProgram n) : CutDecoration t t :=
  match t with
  | .var v => .var v
  | .bot => .bot
  | .top => .top
  | .app f x => .app (refl f) (refl x)
  | .join f x => .join (refl f) (refl x)
  | .lam b => .lam (refl b)
  | .kon b => .kon (refl b)
  | .cut p b => .cut p (refl b)

def trans {n : Nat} {t u v : CutProgram n} (d : CutDecoration t u)
    (e : CutDecoration u v) : CutDecoration t v :=
  match e with
  | .var v => by cases d with | var => exact .var v
  | .bot => by cases d with | bot => exact .bot
  | .top => by cases d with | top => exact .top
  | .app ef ex => by cases d with | app df dx => exact .app (df.trans ef) (dx.trans ex)
  | .join ef ex => by cases d with | join df dx => exact .join (df.trans ef) (dx.trans ex)
  | .lam eb => by cases d with | lam db => exact .lam (db.trans eb)
  | .kon eb => by cases d with | kon db => exact .kon (db.trans eb)
  | .cut p eb => by
    cases d with
    | cut _ db => exact .cut p (db.trans eb)
    | mask _ db => exact .mask p (db.trans eb)
  | .mask p eb => .mask p (d.trans eb)

def rename {n m : Nat} {t u : CutProgram n} (d : CutDecoration t u) (ρ : Fin n → Fin m) :
    CutDecoration (t.rename ρ) (u.rename ρ) :=
  match d with
  | .var v => .var (ρ v)
  | .bot => .bot
  | .top => .top
  | .app f x => .app (f.rename ρ) (x.rename ρ)
  | .join f x => .join (f.rename ρ) (x.rename ρ)
  | .lam b => .lam (b.rename (LambdaKappa.liftRen ρ))
  | .kon b => .kon (b.rename ρ)
  | .cut p b => .cut p (b.rename ρ)
  | .mask p b => .mask p (b.rename ρ)

def subst {n m : Nat} {t u : CutProgram n} (d : CutDecoration t u)
    (σ τ : Fin n → CutProgram m) (ds : ∀ i, CutDecoration (σ i) (τ i)) :
    CutDecoration (t.subst σ) (u.subst τ) :=
  match d with
  | .var v => ds v
  | .bot => .bot
  | .top => .top
  | .app f x => .app (f.subst σ τ ds) (x.subst σ τ ds)
  | .join f x => .join (f.subst σ τ ds) (x.subst σ τ ds)
  | .lam b => .lam (b.subst (CutProgram.liftSub σ) (CutProgram.liftSub τ)
      (fun i => Fin.cases (.var 0) (fun j => (ds j).rename Fin.succ) i))
  | .kon b => .kon (b.subst σ τ ds)
  | .cut p b => .cut p (b.subst σ τ ds)
  | .mask p b => .mask p (b.subst σ τ ds)

def substZero {n : Nat} {b c : CutProgram (n + 1)} {x y : CutProgram n}
    (db : CutDecoration b c) (dx : CutDecoration x y) :
    CutDecoration (b.substZero x) (c.substZero y) := by
  unfold CutProgram.substZero
  apply db.subst
  intro i
  exact Fin.cases dx (fun j => .var j) i

end CutDecoration

open Observation (Behavior)

structure DecorationRoot {n : Nat} (t u : CutProgram n) where
  core : CutProgram n
  projection : EtaProjection
  native : NativeCutDecoration t core
  correct : ∀ env, u.denote env = Observation.Behavior.app projection.denote (core.denote env)

def DecorationRoot.ofNative {n : Nat} {t u : CutProgram n} (d : NativeCutDecoration t u) :
    DecorationRoot t u := ⟨u, .identity, d, fun _ => (Observation.Behavior.identity_apply _).symm⟩

def CutDecoration.root {n : Nat} {t u : CutProgram n} (d : CutDecoration t u) : DecorationRoot t u :=
  match d with
  | .var v => .ofNative (.var v)
  | .bot => .ofNative .bot
  | .top => .ofNative .top
  | .app f x => .ofNative (.app f x)
  | .join f x => .ofNative (.join f x)
  | .lam b => .ofNative (.lam b)
  | .kon b => .ofNative (.kon b)
  | .cut p b => .ofNative (.cut p b)
  | .mask p b =>
    let r := b.root
    ⟨r.core, p.compose r.projection, r.native, fun env => by
      rw [CutProgram.denote_cut, r.correct, EtaProjection.denote_compose,
        Observation.Behavior.comp_apply]⟩

inductive CutDecorations : {n : Nat} → List (CutProgram n) → List (CutProgram n) → Type where
  | nil {n : Nat} : CutDecorations ([] : List (CutProgram n)) []
  | cons {n : Nat} {t u : CutProgram n} {args rest : List (CutProgram n)} :
      CutDecoration t u → CutDecorations args rest → CutDecorations (t :: args) (u :: rest)

def CutDecorations.refl {n : Nat} (xs : List (CutProgram n)) : CutDecorations xs xs :=
  match xs with
  | [] => .nil
  | x :: xs => .cons (CutDecoration.refl x) (refl xs)

def CutDecorations.trans {n : Nat} {xs ys zs : List (CutProgram n)}
    (d : CutDecorations xs ys) (e : CutDecorations ys zs) : CutDecorations xs zs :=
  match d, e with
  | .nil, .nil => .nil
  | .cons x xs, .cons y ys => .cons (x.trans y) (xs.trans ys)

def CutDecoration.apps {n : Nat} {f g : CutProgram n} {xs ys : List (CutProgram n)}
    (d : CutDecoration f g) (ds : CutDecorations xs ys) : CutDecoration (f.apps xs) (g.apps ys) :=
  match ds with
  | .nil => d
  | .cons x xs => CutDecoration.apps (f := .app _ _) (g := .app _ _) (.app d x) xs

theorem CutDecorations.length {n : Nat} {xs ys : List (CutProgram n)} (d : CutDecorations xs ys) :
    xs.length = ys.length := by
  induction d with
  | nil => rfl
  | cons _ _ h => exact congrArg Nat.succ h

structure CutDecorationSplit {n : Nat} (xs ys zs : List (CutProgram n)) where
  front : List (CutProgram n)
  back : List (CutProgram n)
  append_eq : zs = front ++ back
  left : CutDecorations xs front
  right : CutDecorations ys back

def CutDecorations.split {n : Nat} (xs ys : List (CutProgram n)) {zs : List (CutProgram n)}
    (d : CutDecorations (xs ++ ys) zs) : CutDecorationSplit xs ys zs :=
  match xs, d with
  | [], d => ⟨[], zs, rfl, .nil, d⟩
  | _ :: xs, .cons (u := z) dx ds =>
    let r := CutDecorations.split xs ys ds
    ⟨z :: r.front, r.back, congrArg (List.cons z) r.append_eq, .cons dx r.left, r.right⟩

def CutDecorations.rename {n m : Nat} {xs ys : List (CutProgram n)} (d : CutDecorations xs ys)
    (ρ : Fin n → Fin m) :
    CutDecorations (xs.map (CutProgram.rename ρ)) (ys.map (CutProgram.rename ρ)) :=
  match d with
  | .nil => .nil
  | .cons x xs => .cons (x.rename ρ) (xs.rename ρ)

def CutDecorations.append {n : Nat} {xs ys us vs : List (CutProgram n)}
    (d : CutDecorations xs ys) (e : CutDecorations us vs) : CutDecorations (xs ++ us) (ys ++ vs) :=
  match d with
  | .nil => e
  | .cons x xs => .cons x (xs.append e)

end Hstar
