module

public import Hstar.HOL.Model
public import Hstar.Oracle.AppliedTheory
import Hstar.Projection.Representation

/-! # Simple type theory with simultaneous instantiation

Term slots use de Bruijn indices. Type variables live in a separate namespace.
Equality is binary and can be partially applied by abstraction.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.HOL
open Hstar.Membership.Relations Projection.CIC Sets
variable {n m : ℕ} {M : Model}

inductive Ty where
  | var (i : ℕ)
  | bool
  | ind
  | arr (a b : Ty)
  deriving DecidableEq

abbrev Context (n : ℕ) := Fin n → Ty
/-- Type substitution changes carriers and preserves the choice graphs. -/
structure Val (M : Model) where
  carrier : ℕ → M.A
  graph : M.A → M.A
  covers : ∀ a, Covers M (graph a) a

def standard (M : Model) (σ : ℕ → M.A) : Val M := ⟨σ, Sets.selector M, fun _ => selects M⟩

instance : CoeFun (Val M) (fun _ => ℕ → M.A) := ⟨Val.carrier⟩

def Val.choice (ρ : Val M) (a : M.A) := choiceWith M (ρ.graph a) a

def Good (ρ : Val M) := ∀ i, InhabitedSet M (ρ i)

namespace Ty
def sub (σ : ℕ → Ty) : Ty → Ty
  | .var i => σ i
  | .bool => .bool
  | .ind => .ind
  | .arr a b => .arr (sub σ a) (sub σ b)

def denote (ρ : Val M) : Ty → M.A
  | .var i => ρ i
  | .bool => M.prop
  | .ind => M.nat
  | .arr a b => Sets.arr M (denote ρ a) (denote ρ b)

theorem inhabited (a : Ty) {ρ : Val M} (h : Good ρ) : InhabitedSet M (a.denote ρ) := by
  induction a with
  | var i => exact h i
  | bool => exact ⟨_,M.proof_type True⟩
  | ind => exact ⟨_,M.natural.1.1⟩
  | arr a b _ j =>
    obtain ⟨y,i⟩ := j
    exact ⟨_,lambda M (f := fun _ => y) (M.sets.point y) (fun _ _ => i)⟩

def instantiate (σ : ℕ → Ty) (ρ : Val M) : Val M :=
  ⟨fun i => (σ i).denote ρ,ρ.graph,ρ.covers⟩

theorem denote_sub (a : Ty) (σ : ℕ → Ty) (ρ : Val M) :
    (a.sub σ).denote ρ = a.denote (Ty.instantiate σ ρ) := by
  induction a <;> simp_all only [sub,denote,instantiate]
end Ty

inductive Tm : ℕ → Type where
  | var {n : ℕ} (i : Fin n) : Tm n
  | app {n : ℕ} (f x : Tm n) : Tm n
  | lam {n : ℕ} (a : Ty) (t : Tm (n + 1)) : Tm n
  | eq {n : ℕ} (x y : Tm n) : Tm n
  | select {n : ℕ} (a : Ty) : Tm n

namespace Tm

def ren : {n m : ℕ} → Tm n → (Fin n → Fin m) → Tm m
  | _, _, .var i, r => .var (r i)
  | _, _, .app f x, r => .app (f.ren r) (x.ren r)
  | _, _, .lam a t, r => .lam a (t.ren (Hstar.Membership.lift r))
  | _, _, .eq x y, r => .eq (x.ren r) (y.ren r)
  | _, _, .select a, _ => .select a

def wk (t : Tm n) := t.ren Fin.succ

def lift (σ : Fin n → Tm m) : Fin (n + 1) → Tm (m + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).wk)

def inst : {n m : ℕ} → Tm n → (Fin n → Tm m) → Tm m
  | _, _, .var i, σ => σ i
  | _, _, .app f x, σ => .app (f.inst σ) (x.inst σ)
  | _, _, .lam a t, σ => .lam a (t.inst (lift σ))
  | _, _, .eq x y, σ => .eq (x.inst σ) (y.inst σ)
  | _, _, .select a, _ => .select a

def plug (t : Tm (n + 1)) (x : Tm n) := t.inst (Fin.cases x Tm.var)

def types : {n : ℕ} → Tm n → (ℕ → Ty) → Tm n
  | _, .var i, _ => .var i
  | _, .app f x, σ => .app (f.types σ) (x.types σ)
  | _, .lam a t, σ => .lam (a.sub σ) (t.types σ)
  | _, .eq x y, σ => .eq (x.types σ) (y.types σ)
  | _, .select a, σ => .select (a.sub σ)

def run : {n : ℕ} → Tm n → Val M → Env M n → M.A
  | _, .var i, _, v => v i
  | _, .app f x, ρ, v => M.app (f.run ρ v) (x.run ρ v)
  | _, .lam a t, ρ, v => M.lam (a.denote ρ) (fun x => t.run ρ (push x v))
  | _, .eq x y, ρ, v => M.proof (x.run ρ v = y.run ρ v)
  | _, .select a, ρ, _ => ρ.choice (a.denote ρ)

theorem run_ren (t : Tm n) (r : Fin n → Fin m) (ρ : Val M) (v : Env M m) :
    (t.ren r).run ρ v = t.run ρ (v ∘ r) := by
  induction t generalizing m with
  | lam a t ih =>
    rw [ren,run,run]
    apply congrArg (M.lam _)
    funext x
    rw [ih]
    apply congrArg (t.run ρ)
    funext i
    cases i using Fin.cases <;> rfl
  | _ => simp only [ren,run,Function.comp_apply, *]

theorem run_wk (t : Tm n) (ρ : Val M) (v : Env M n) (x : M.A) :
    t.wk.run ρ (push x v) = t.run ρ v := t.run_ren Fin.succ ρ _

theorem run_inst (t : Tm n) (σ : Fin n → Tm m) (ρ : Val M) (v : Env M m) :
    (t.inst σ).run ρ v = t.run ρ (fun i => (σ i).run ρ v) := by
  induction t generalizing m with
  | lam a t ih =>
    rw [inst,run,run]
    apply congrArg (M.lam _)
    funext x
    rw [ih]
    apply congrArg (t.run ρ)
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact run_wk ..
  | _ => simp only [inst,run, *]

theorem run_plug (t : Tm (n + 1)) (x : Tm n) (ρ : Val M) (v : Env M n) :
    (t.plug x).run ρ v = t.run ρ (push (x.run ρ v) v) := by
  rw [plug,run_inst]
  apply congrArg (t.run ρ)
  funext i
  cases i using Fin.cases <;> rfl

/-- Distinct term slots remain distinct even when their types become equal. -/
theorem run_types (t : Tm n) (σ : ℕ → Ty) (ρ : Val M) (v : Env M n) :
    (t.types σ).run ρ v = t.run (Ty.instantiate σ ρ) v := by
  induction t <;> simp only [types,run,Ty.denote_sub, *]
  rfl

/-- Finite parameter slots stand for type carriers and choice graphs. -/
inductive Slot where
  | carrier (a : Ty)
  | epsilon (a : Ty)
  deriving DecidableEq

def Slot.read (ρ : Val M) : Slot → M.A
  | .carrier a => a.denote ρ
  | .epsilon a => ρ.choice (a.denote ρ)

def slots : {n : ℕ} → Tm n → List Slot
  | _, .var _ => []
  | _, .app f x | _, .eq f x => f.slots ++ x.slots
  | _, .lam a t => .carrier a :: t.slots
  | _, .select a => [.epsilon a]

def emit : {n m : ℕ} → Tm n → (Fin n → Fin m) → (Slot → Exp m) → Exp m
  | _, _, .var i, r, _ => .var (r i)
  | _, _, .app f x, r, c => .app (f.emit r c) (x.emit r c)
  | _, _, .lam a t, r, c => .lam (c (.carrier a))
      (t.emit (Hstar.Membership.lift r) (fun s => (c s).wk))
  | _, _, .eq x y, r, c => .eq (x.emit r c) (y.emit r c)
  | _, _, .select a, _, c => c (.epsilon a)

theorem emit_run (t : Tm n) (r : Fin n → Fin m) (c : Slot → Exp m)
    (ρ : Val M) (v : Env M m) (h : ∀ s ∈ t.slots, (c s).run M v = s.read ρ) :
    (t.emit r c).run M v = t.run ρ (v ∘ r) := by
  induction t generalizing m with
  | var => rfl
  | select => exact h _ (.head _)
  | app f x i j =>
    exact congrArg₂ M.app (i r c v fun s k => h s (List.mem_append_left _ k))
      (j r c v fun s k => h s (List.mem_append_right _ k))
  | eq x y i j =>
    exact congrArg₂ (fun a b => M.proof (a = b)) (i r c v fun s k => h s (List.mem_append_left _ k))
      (j r c v fun s k => h s (List.mem_append_right _ k))
  | lam a t ih =>
    apply congrArg₂ M.lam (h _ (.head _))
    funext x
    rw [ih _ (fun s => (c s).wk) (push x v) (fun s k => h s (.tail _ k))]
    apply congrArg (t.run ρ)
    funext i
    cases i using Fin.cases <;> rfl

theorem named (t : Tm (n + 1)) (ρ : Val M) (v : Env M n) :
    M.ok (Graph (fun x => t.run ρ (push x v))) := by
  let l := t.slots
  let w : Env M l.length := fun i => (l.get i).read ρ
  let u := Fin.append v w
  let r := Hstar.Membership.lift (Fin.castAdd l.length : Fin n → _)
  let c : Slot → Exp (n + l.length + 1) := fun s =>
    if h : l.idxOf s < l.length then .var (Fin.natAdd n ⟨_,h⟩).succ else .nil
  apply transport ((t.emit r c).named M u)
  intro x y
  have a (s) (i : s ∈ t.slots) : (c s).run M (push x u) = s.read ρ := by
    have k : l.idxOf s < l.length := List.idxOf_lt_length_iff.mpr i
    simp only [c,dite_eq_left k]
    change u (Fin.natAdd n ⟨_,k⟩) = _
    rw [show u = Fin.append v w from rfl,Fin.append_right]
    exact congrArg (Slot.read ρ) (List.getElem_idxOf k)
  have e : push x u ∘ r = push x v := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.append_left v w j
  change (t.emit r c).run M (push x u) = y ↔ _
  rw [emit_run _ _ _ ρ _ a,e]
  rfl

end Tm

inductive Typed : {n : ℕ} → Context n → Tm n → Ty → Prop where
  | var {n : ℕ} {Γ : Context n} (i : Fin n) : Typed Γ (.var i) (Γ i)
  | app {n : ℕ} {Γ : Context n} {f x a b} : Typed Γ f (.arr a b) → Typed Γ x a → Typed Γ (.app f x) b
  | lam {n : ℕ} {Γ : Context n} {t a b} : Typed (push a Γ) t b → Typed Γ (.lam a t) (.arr a b)
  | eq {n : ℕ} {Γ : Context n} {x y a} : Typed Γ x a → Typed Γ y a → Typed Γ (.eq x y) .bool
  | select {n : ℕ} {Γ : Context n} (a) : Typed Γ (.select a) (.arr (.arr a .bool) a)

variable {Γ : Context n} {Δ : Context m} {a b : Ty} {x y : Tm n} {ρ : Val M} {v : Env M n}

def Fits (Γ : Context n) (ρ : Val M) (v : Env M n) := ∀ i, M.e (v i) ((Γ i).denote ρ)

theorem Fits.more (h : Fits Γ ρ v) {z} (i : M.e z (a.denote ρ)) : Fits (push a Γ) ρ (push z v) :=
  Fin.cases i h

namespace Typed

theorem unique (i : Typed Γ x a) (j : Typed Γ x b) : a = b := by
  induction i generalizing b with
  | var | select | eq => cases j; rfl
  | app _ _ i _ =>
    cases j with
    | app k _ => exact (Ty.arr.inj (i k)).2
  | lam _ i =>
    cases j with
    | lam k => rw [i k]

theorem ren (i : Typed Γ x a) {r : Fin n → Fin m} (h : ∀ j, Δ (r j) = Γ j) :
    Typed Δ (x.ren r) a := by
  induction i generalizing m with
  | var j => rw [Tm.ren,← h j]; exact .var _
  | app _ _ f g => exact .app (f h) (g h)
  | eq _ _ f g => exact .eq (f h) (g h)
  | select => exact .select _
  | lam _ f =>
    apply Typed.lam
    apply f
    exact Fin.cases rfl h

theorem wk (i : Typed Γ x a) : Typed (push b Γ) x.wk a := i.ren (fun _ => rfl)

theorem inst (i : Typed Γ x a) {σ : Fin n → Tm m} (h : ∀ j, Typed Δ (σ j) (Γ j)) :
    Typed Δ (x.inst σ) a := by
  induction i generalizing m with
  | var j => exact h j
  | app _ _ f g => exact .app (f h) (g h)
  | eq _ _ f g => exact .eq (f h) (g h)
  | select => exact .select _
  | lam _ f =>
    apply Typed.lam
    apply f
    exact Fin.cases (.var 0) (fun j => (h j).wk)

theorem plug {t : Tm (n + 1)} (i : Typed (push a Γ) t b) (j : Typed Γ x a) :
    Typed Γ (t.plug x) b :=
  i.inst (Fin.cases j (fun k => .var k))

theorem types (i : Typed Γ x a) (σ : ℕ → Ty) :
    Typed (Ty.sub σ ∘ Γ) (x.types σ) (a.sub σ) := by
  induction i with
  | var j => exact .var j
  | app _ _ f g => exact .app f g
  | eq _ _ f g => exact .eq f g
  | select => exact .select _
  | @lam n Γ t a b _ f =>
    have e : Ty.sub σ ∘ push a Γ = push (a.sub σ) (Ty.sub σ ∘ Γ) := by
      funext j
      cases j using Fin.cases <;> rfl
    rw [e] at f
    exact .lam f

theorem mem (t : Typed Γ x a) (h : Good ρ) (g : Fits Γ ρ v) :
    M.e (x.run ρ v) (a.denote ρ) := by
  induction t with
  | var i => exact g i
  | app _ _ i j => exact apply_mem M (i g) (j g)
  | lam _ i => exact lambda M (Tm.named ..) (fun _ j => i (g.more j))
  | eq => exact M.proof_type _
  | select => exact choiceWith_mem M (ρ.covers _) (Ty.inhabited _ h)

end Typed

namespace Tm

def top : Tm n := .eq (.lam .bool (.var 0)) (.lam .bool (.var 0))
def all (a : Ty) (p : Tm (n + 1)) : Tm n := .eq (.lam a p) (.lam a top)
def bot : Tm n := all .bool (.var 0)
def neg (p : Tm n) := eq p bot
def someIn (a : Ty) (p : Tm (n + 1)) :=
  app (.lam a p) (.app (.select a) (.lam a p))

def both (p q : Tm n) : Tm n :=
  let b := Ty.arr .bool (.arr .bool .bool)
  .eq (.lam b (.app (.app (.var 0) p.wk) q.wk)) (.lam b (.app (.app (.var 0) top) top))

def injective : Tm (n + 1) :=
  all .ind (all .ind (.eq
    (.eq (.app (.var 2) (.var 1)) (.app (.var 2) (.var 0))) (.eq (.var 1) (.var 0))))

def misses : Tm (n + 1) :=
  someIn .ind (all .ind (neg (.eq (.app (.var 2) (.var 0)) (.var 1))))

def infinity : Tm n := someIn (.arr .ind .ind) (both injective misses)

def Holds (p : Tm n) (ρ : Val M) (v : Env M n) := TrueAt M (p.run ρ v)

theorem holds_eq (x y : Tm n) (ρ : Val M) (v : Env M n) :
    (eq x y).Holds ρ v ↔ x.run ρ v = y.run ρ v := truth ..

theorem holds_top (ρ : Val M) (v : Env M n) : top.Holds ρ v := (holds_eq ..).mpr rfl

end Tm

namespace Typed
open Tm

theorem top : Typed Γ .top .bool := .eq (.lam (.var 0)) (.lam (.var 0))

theorem all {p : Tm (n + 1)} (i : Typed (push a Γ) p .bool) : Typed Γ (.all a p) .bool :=
  .eq (.lam i) (.lam top)

theorem bot : Typed Γ .bot .bool := all (a := .bool) (.var 0)

theorem neg (i : Typed Γ x .bool) : Typed Γ x.neg .bool := .eq i bot

theorem someIn {p : Tm (n + 1)} (i : Typed (push a Γ) p .bool) : Typed Γ (.someIn a p) .bool :=
  .app (.lam i) (.app (.select a) (.lam i))

theorem both (i : Typed Γ x .bool) (j : Typed Γ y .bool) : Typed Γ (.both x y) .bool :=
  .eq (.lam (.app (.app (.var 0) i.wk) j.wk)) (.lam (.app (.app (.var 0) top) top))

theorem injective : Typed (push (.arr .ind .ind) Γ) .injective .bool :=
  .all (.all (.eq (.eq (.app (.var 2) (.var 1)) (.app (.var 2) (.var 0))) (.eq (.var 1) (.var 0))))

theorem misses : Typed (push (.arr .ind .ind) Γ) .misses .bool :=
  .someIn (.all (.neg (.eq (.app (.var 2) (.var 0)) (.var 1))))

theorem infinity : Typed Γ .infinity .bool := .someIn (.both injective misses)

end Typed

namespace Tm
variable {p : Tm (n + 1)}

theorem holds_all (i : Typed (push a Γ) p .bool) (h : Good ρ) (g : Fits Γ ρ v) :
    (all a p).Holds ρ v ↔ ∀ z, M.e z (a.denote ρ) → p.Holds ρ (push z v) := by
  rw [all,holds_eq]
  have j (z) (k : M.e z (a.denote ρ)) :
      M.app ((lam a p).run ρ v) z = M.app ((lam a top).run ρ v) z ↔ p.Holds ρ (push z v) := by
    rw [run,run,M.beta (p.named ρ v) k,M.beta (top.named ρ v) k,
      bool_eq M (i.mem h (g.more k)) (Typed.top.mem h (g.more k))]
    exact iff_true_right (holds_top ρ (push z v))
  exact ⟨fun e z k => (j z k).mp (by rw [e]),fun u =>
    Sets.ext M ((Typed.lam i).mem h g) ((Typed.lam Typed.top).mem h g) fun z k =>
      (j z k).mpr (u z k)⟩

theorem holds_some (i : Typed (push a Γ) p .bool) (h : Good ρ) (g : Fits Γ ρ v) :
    (someIn a p).Holds ρ v ↔ ∃ z, M.e z (a.denote ρ) ∧ p.Holds ρ (push z v) := by
  have j := (Typed.lam i).mem h g
  have k := apply_mem M (choiceWith_mem M (ρ.covers _) (a.inhabited h)) j
  have beta {z} (l : M.e z (a.denote ρ)) :
      M.app ((lam a p).run ρ v) z = p.run ρ (push z v) := M.beta (p.named ρ v) l
  change TrueAt M (M.app ((lam a p).run ρ v) (M.app (ρ.choice (a.denote ρ)) ((lam a p).run ρ v))) ↔ _
  refine ⟨fun e => ⟨_,k,?_⟩,?_⟩
  · rwa [Val.choice,beta k] at e
  rintro ⟨z,l,e⟩
  apply selectWith_ax M (ρ.covers _) j l
  rwa [beta l]

theorem not_bot (ρ : Val M) (v : Env M n) : ¬ bot.Holds ρ v := by
  intro e
  have u := (holds_eq ..).mp e
  have j := congrArg (fun f => M.app f (M.proof False)) u
  change M.app (M.lam M.prop id) _ = M.app (M.lam M.prop (fun x => top.run ρ (push x v))) _ at j
  rw [M.beta (f := id) M.sets.eq (M.proof_type _),id_eq,M.beta (top.named ρ v) (M.proof_type _)] at j
  exact (truth M False).mp (j.symm ▸ (holds_top ρ (push (M.proof False) v) :
    TrueAt M (top.run ρ (push (M.proof False) v))))

theorem holds_neg (i : Typed Γ x .bool) (h : Good ρ) (g : Fits Γ ρ v) :
    x.neg.Holds ρ v ↔ ¬ x.Holds ρ v := by
  rw [neg,holds_eq,bool_eq M (i.mem h g) (Typed.bot.mem h g)]
  change (x.Holds ρ v ↔ bot.Holds ρ v) ↔ _
  simp only [not_bot,iff_false]

/-- Testing the two curried projections recovers the two conjuncts. -/
theorem holds_both (i : Typed Γ x .bool) (j : Typed Γ y .bool) (h : Good ρ) (g : Fits Γ ρ v) :
    (both x y).Holds ρ v ↔ x.Holds ρ v ∧ y.Holds ρ v := by
  have e := bool_eq M (i.mem h g) (Typed.top.mem h g)
  have k := bool_eq M (j.mem h g) (Typed.top.mem h g)
  have t := holds_top ρ v
  rw [both,holds_eq]
  constructor
  · intro a
    let b := arr M M.prop (arr M M.prop M.prop)
    have test (f) (hf : M.e f b) :
        M.app (M.app f (x.run ρ v)) (y.run ρ v) = M.app (M.app f (top.run ρ v)) (top.run ρ v) := by
      have u := congrArg (fun p => M.app p f) a
      have z : M.e f ((Ty.arr .bool (.arr .bool .bool)).denote ρ) := hf
      rw [run,run,M.beta (named _ ρ v) z,M.beta (named _ ρ v) z] at u
      simp only [run,run_wk] at u
      exact u
    have u : M.ok (Graph (fun z => M.lam M.prop (fun _ => z))) :=
      (Exp.lam .prop (.var 1)).named M Fin.elim0
    have l := test _ (lambda M u (fun z iz => lambda M (f := fun _ => z)
      (M.sets.point z) (fun _ _ => iz)))
    have r := test _ (lambda M (f := fun _ => M.lam M.prop id) (M.sets.point _)
      (fun _ _ => lambda M (f := id) M.sets.eq (fun _ a => a)))
    have ix : M.e (x.run ρ v) M.prop := i.mem h g
    have iy : M.e (y.run ρ v) M.prop := j.mem h g
    have it : M.e (top.run ρ v) M.prop := Typed.top.mem h g
    rw [M.beta u ix,M.beta u it,M.beta (f := fun _ => _) (M.sets.point _) iy,
      M.beta (f := fun _ => _) (M.sets.point _) it] at l
    rw [M.beta (f := fun _ => _) (M.sets.point _) ix,M.beta (f := fun _ => _) (M.sets.point _) it,
      M.beta (f := id) M.sets.eq iy,M.beta (f := id) M.sets.eq it] at r
    exact ⟨(e.mp l).mpr t,(k.mp r).mpr t⟩
  rintro ⟨u,w⟩
  apply congrArg (M.lam _)
  funext f
  simp only [run,run_wk,e.mpr (iff_of_true u t),k.mpr (iff_of_true w t)]
  rfl

/-- The closed term says exactly that some self-map is injective and omits a value. -/
theorem infinity_iff (h : Good ρ) (g : Fits Γ ρ v) : infinity.Holds ρ v ↔
    ∃ f, M.e f (arr M M.nat M.nat) ∧
      (∀ x, M.e x M.nat → ∀ y, M.e y M.nat → M.app f x = M.app f y → x = y) ∧
      ∃ z, M.e z M.nat ∧ ∀ x, M.e x M.nat → M.app f x ≠ z := by
  rw [infinity,holds_some (Typed.both Typed.injective Typed.misses) h g]
  refine exists_congr fun f => and_congr_right fun i => ?_
  have u := g.more (a := .arr .ind .ind) i
  rw [holds_both Typed.injective Typed.misses h u]
  refine and_congr ?_ ?_
  · have j : Typed (push .ind (push (.arr .ind .ind) Γ))
        (.all .ind (.eq (.eq (.app (.var 2) (.var 1)) (.app (.var 2) (.var 0)))
          (.eq (.var 1) (.var 0)))) .bool :=
      .all (.eq (.eq (.app (.var 2) (.var 1)) (.app (.var 2) (.var 0))) (.eq (.var 1) (.var 0)))
    rw [injective,holds_all j h u]
    refine forall_congr' fun x => imp_congr_right fun ix => ?_
    rw [holds_all (.eq (.eq (.app (.var 2) (.var 1)) (.app (.var 2) (.var 0))) (.eq (.var 1) (.var 0)))
      h (u.more ix)]
    refine forall_congr' fun y => imp_congr_right fun _ => ?_
    rw [holds_eq]
    change M.proof (M.app f x = M.app f y) = M.proof (x = y) ↔ _
    rw [bool_eq M (M.proof_type _) (M.proof_type _),truth,truth]
    exact ⟨Iff.mp,fun e => ⟨e,congrArg (M.app f)⟩⟩
  rw [misses,holds_some (.all (.neg (.eq (.app (.var 2) (.var 0)) (.var 1)))) h u]
  refine exists_congr fun z => and_congr_right fun iz => ?_
  rw [holds_all (.neg (.eq (.app (.var 2) (.var 0)) (.var 1))) h (u.more iz)]
  refine forall_congr' fun x => imp_congr_right fun ix => ?_
  rw [holds_neg (.eq (.app (.var 2) (.var 0)) (.var 1)) h ((u.more iz).more ix),holds_eq]
  rfl

theorem holds_infinity (h : Good ρ) (g : Fits Γ ρ v) : infinity.Holds ρ v :=
  (infinity_iff h g).mpr (Sets.infinity M)

end Tm

/-! ## Scoped definitions

The new type occupies type slot zero. The newest term is its abstraction
function and the next is its representation function. Raising the old
sequent past these slots prevents either name from escaping.
-/
namespace Extension

def shift (i : ℕ) := Ty.var (i+1)
def old (t : Tm n) := (t.types shift).wk.wk
def context (Γ : Context n) (a : Ty) :=
  push (Ty.arr (a.sub shift) (.var 0))
    (push (Ty.arr (.var 0) (a.sub shift)) (Ty.sub shift ∘ Γ))

def cancel : Tm (n+2) :=
  .eq (.lam (.var 0) (.app (.var 1) (.app (.var 2) (.var 0)))) (.lam (.var 0) (.var 0))

def range (a : Ty) (p : Tm n) : Tm (n+2) :=
  .eq (.lam (a.sub shift) (.app (old p).wk (.var 0)))
    (.lam (a.sub shift) (.eq (.app (.var 2) (.app (.var 1) (.var 0))) (.var 0)))

def expand (ρ : Val M) (d : M.A) : Val M :=
  ⟨fun i => Nat.casesOn i d ρ.carrier,ρ.graph,ρ.covers⟩

theorem denote_shift (a : Ty) (ρ : Val M) (d : M.A) :
    (a.sub shift).denote (expand ρ d) = a.denote ρ := a.denote_sub ..

theorem old_run (t : Tm n) (ρ : Val M) (d r s : M.A) (v : Env M n) :
    (old t).run (expand ρ d) (push r (push s v)) = t.run ρ v := by
  rw [old,Tm.run_wk,Tm.run_wk,Tm.run_types]
  rfl

theorem cancel_type : Typed (context Γ a) Extension.cancel .bool :=
  .eq (.lam (.app (.var 1) (.app (.var 2) (.var 0)))) (.lam (.var 0))

theorem range_type {p : Tm n} (j : Typed Γ p (.arr a .bool)) :
    Typed (context Γ a) (range a p) .bool :=
  .eq (.lam (.app (j.types shift).wk.wk.wk (.var 0)))
    (.lam (.eq (.app (.var 2) (.app (.var 1) (.var 0))) (.var 0)))

theorem realize {p : Tm n} (i : Typed Γ p (.arr a .bool)) (h : Good ρ) (g : Fits Γ ρ v)
    {d r s : M.A} (e : Definition M (a.denote ρ) (p.run ρ v) d r s) :
    Good (expand ρ d) ∧ Fits (context Γ a) (expand ρ d) (push r (push s v)) ∧
    cancel.Holds (expand ρ d) (push r (push s v)) ∧
    (range a p).Holds (expand ρ d) (push r (push s v)) := by
  have t : Fits (Ty.sub shift ∘ Γ) (expand ρ d) v := fun j => by
    rw [Function.comp_apply,denote_shift]
    exact g j
  have u : Fits (context Γ a) (expand ρ d) (push r (push s v)) := by
    apply Fits.more
    · apply t.more
      rw [Ty.denote,denote_shift]
      exact e.repType
    rw [Ty.denote,denote_shift]
    exact e.absType
  refine ⟨fun j => Nat.casesOn j e.inhabited h,u,?_,?_⟩
  · apply (Tm.holds_eq ..).mpr
    change M.lam d (fun x => M.app r (M.app s x)) = M.lam d id
    have k : M.ok (Graph fun x => M.app r (M.app s x)) :=
      (Exp.app (.var 1) (.app (.var 2) (.var 0))).named M (push r (push s Fin.elim0))
    apply M.zfc.ext
    intro z
    rw [M.lam_mem d k,M.lam_mem d (f := id) M.sets.eq]
    exact exists_congr fun x => and_congr_right fun j => by rw [e.cancel x j]; rfl
  apply (Tm.holds_eq ..).mpr
  simp only [Tm.run,Tm.run_wk,old_run,denote_shift]
  change M.lam (a.denote ρ) (M.app (p.run ρ v)) =
    M.lam (a.denote ρ) (fun y => M.proof (M.app s (M.app r y) = y))
  have k : M.ok (Graph fun y => M.proof (M.app s (M.app r y) = y)) :=
    (Exp.eq (.app (.var 2) (.app (.var 1) (.var 0))) (.var 0)).named M
      (push r (push s Fin.elim0))
  apply M.zfc.ext
  intro z
  rw [M.lam_mem _ (M.app_named _),M.lam_mem _ k]
  refine exists_congr fun y => and_congr_right fun j => ?_
  rw [(bool_eq M (apply_mem M (i.mem h g) j) (M.proof_type _)).mpr
    ((e.range y j).trans (truth ..).symm)]

end Extension

/-! ## The ten inference rules, three axiom schemes and two local definitions -/

/-- Application congruence has a second spelling for the fully applied
equality constant, which has its own binary term constructor. -/
inductive Combination where
  | app (a b : Ty)
  | eq (a : Ty)

def Combination.left : Combination → Ty
  | .app a b => .arr a b
  | .eq a => a

def Combination.right : Combination → Ty
  | .app a _ | .eq a => a

def Combination.build : Combination → Tm n → Tm n → Tm n
  | .app .. => Tm.app
  | .eq .. => Tm.eq

inductive Derives : {n : ℕ} → Context n → List (Tm n) → Tm n → Prop where
  | refl {n : ℕ} {Γ : Context n} {H t a} : Typed Γ t a → Derives Γ H (.eq t t)
  | trans {n : ℕ} {Γ : Context n} {H x y z} :
      Derives Γ H (.eq x y) → Derives Γ H (.eq y z) → Derives Γ H (.eq x z)
  | mkComb {n : ℕ} {Γ : Context n} {H f g x y} (op : Combination) :
      Typed Γ f op.left → Typed Γ x op.right → Derives Γ H (.eq f g) → Derives Γ H (.eq x y) →
      Derives Γ H (.eq (op.build f x) (op.build g y))
  | abs {n : ℕ} {Γ : Context n} {H : List (Tm n)} {a t u} :
      Derives (push a Γ) (H.map Tm.wk) (.eq t u) → Derives Γ H (.eq (.lam a t) (.lam a u))
  | beta {n : ℕ} {Γ : Context n} {H t a b x} :
      Typed (push a Γ) t b → Typed Γ x a → Derives Γ H (.eq (.app (.lam a t) x) (t.plug x))
  | assume {n : ℕ} {Γ : Context n} {H : List (Tm n)} {p} :
      Typed Γ p .bool → p ∈ H → Derives Γ H p
  | eqMp {n : ℕ} {Γ : Context n} {H p q} :
      Derives Γ H (.eq p q) → Derives Γ H p → Derives Γ H q
  | deductAntisym {n : ℕ} {Γ : Context n} {H p q} :
      Derives Γ (p :: H) q → Derives Γ (q :: H) p → Derives Γ H (.eq p q)
  | inst {n m : ℕ} {Γ : Context n} {Δ : Context m} {H p L} (σ : Fin n → Tm m) :
      (∀ i, Typed Δ (σ i) (Γ i)) → Derives Γ H p →
      (H.map fun q => q.inst σ) ⊆ L → Derives Δ L (p.inst σ)
  | instType {n : ℕ} {Γ : Context n} {H p L} (σ : ℕ → Ty) :
      Derives Γ H p → (H.map fun q => q.types σ) ⊆ L →
      Derives (Ty.sub σ ∘ Γ) L (p.types σ)
  | etaAx {n : ℕ} {Γ : Context n} {H a b f} :
      Typed Γ f (.arr a b) → Derives Γ H (.eq (.lam a (.app f.wk (.var 0))) f)
  | selectAx {n : ℕ} {Γ : Context n} {H a p x} :
      Typed Γ p (.arr a .bool) → Typed Γ x a → Derives Γ H (.app p x) →
      Derives Γ H (.app p (.app (.select a) p))
  | infinityAx {n : ℕ} {Γ : Context n} {H} : Derives Γ H .infinity
  | define {n : ℕ} {Γ : Context n} {H : List (Tm n)} {t a q} :
      Typed Γ t a → Typed Γ q .bool →
      Derives (push a Γ) (.eq (.var 0) t.wk :: H.map Tm.wk) q.wk → Derives Γ H q
  | typedef {n : ℕ} {Γ : Context n} {H : List (Tm n)} {p a x q} :
      Typed Γ p (.arr a .bool) → Typed Γ x a → Typed Γ q .bool → Derives Γ H (.app p x) →
      Derives (Extension.context Γ a)
        (Extension.cancel :: Extension.range a p :: H.map Extension.old) (Extension.old q) →
      Derives Γ H q

variable {H : List (Tm n)} {p : Tm n}

theorem Typed.right (i : Typed Γ (.eq x y) .bool) (j : Typed Γ x a) : Typed Γ y a := by
  cases i with
  | eq t u => exact t.unique j ▸ u

theorem Derives.typed (d : Derives Γ H p) : Typed Γ p .bool := by
  induction d with
  | refl t => exact .eq t t
  | trans _ _ i j =>
    cases i with
    | eq x y => exact .eq x (j.right y)
  | mkComb op f x _ _ i j =>
    cases op with
    | app => exact .eq (.app f x) (.app (i.right f) (j.right x))
    | eq => exact .eq (.eq f x) (.eq (i.right f) (j.right x))
  | abs _ i =>
    cases i with
    | eq t u => exact .eq (.lam t) (.lam u)
  | beta t x => exact .eq (.app (.lam t) x) (t.plug x)
  | assume t _ => exact t
  | eqMp _ _ i j => exact i.right j
  | deductAntisym _ _ i j => exact .eq j i
  | inst _ k _ _ i => exact i.inst k
  | instType σ _ _ i => exact i.types σ
  | etaAx t => exact .eq (.lam (.app t.wk (.var 0))) t
  | selectAx i _ _ _ => exact .app i (.app (.select _) i)
  | infinityAx => exact .infinity
  | define _ i _ _ | typedef _ _ i _ _ _ _ => exact i

def Assume (H : List (Tm n)) (ρ : Val M) (v : Env M n) :=
  ∀ p ∈ H, p.Holds ρ v

theorem Assume.add (k : Assume H ρ v) (i : p.Holds ρ v) : Assume (p :: H) ρ v := by
  intro q j
  rcases List.mem_cons.mp j with rfl|t
  · exact i
  exact k _ t

theorem Assume.wk (k : Assume H ρ v) (x : M.A) : Assume (H.map Tm.wk) ρ (push x v) := by
  intro p j
  obtain ⟨q,i,rfl⟩ := List.mem_map.mp j
  rw [Tm.Holds,Tm.run_wk]
  exact k _ i

/-- Soundness at every nonempty type valuation and every well-typed environment.
No restriction on the number or size of type instantiations is needed. -/
theorem Derives.valid (d : Derives Γ H p) (h : Good ρ) (g : Fits Γ ρ v)
    (k : Assume H ρ v) : p.Holds ρ v := by
  induction d generalizing ρ with
  | refl => exact (Tm.holds_eq ..).mpr rfl
  | trans _ _ i j =>
    exact (Tm.holds_eq ..).mpr (((Tm.holds_eq ..).mp (i h g k)).trans ((Tm.holds_eq ..).mp (j h g k)))
  | mkComb op _ _ _ _ i j =>
    apply (Tm.holds_eq ..).mpr
    cases op <;> simp only [Combination.build,Tm.run,(Tm.holds_eq ..).mp (i h g k),
      (Tm.holds_eq ..).mp (j h g k)]
  | @abs n Γ H a t u _ i =>
    apply (Tm.holds_eq ..).mpr
    apply M.zfc.ext
    intro z
    rw [Tm.run,Tm.run,M.lam_mem _ (t.named ρ v),M.lam_mem _ (u.named ρ v)]
    exact exists_congr fun x => and_congr_right fun l => by
      rw [(Tm.holds_eq ..).mp (i h (g.more l) (k.wk x))]
  | @beta n Γ H t a b x _ j =>
    apply (Tm.holds_eq ..).mpr
    rw [Tm.run,Tm.run,Tm.run_plug,M.beta (t.named ρ v) (j.mem h g)]
  | assume _ i => exact k _ i
  | eqMp _ _ i j =>
    rw [Tm.Holds,← (Tm.holds_eq ..).mp (i h g k)]
    exact j h g k
  | deductAntisym t u i j =>
    exact (Tm.holds_eq ..).mpr ((bool_eq M (u.typed.mem h g) (t.typed.mem h g)).mpr
      ⟨fun l => i h g (k.add l),fun l => j h g (k.add l)⟩)
  | @inst n m Γ Δ H p L σ t _ inc i =>
    rw [Tm.Holds,Tm.run_inst]
    apply i h (show Fits Γ ρ (fun j => (σ j).run ρ v) from fun j => (t j).mem h g)
    intro q l
    have e := k _ (inc (List.mem_map_of_mem (f := fun q => Tm.inst q σ) l))
    rwa [Tm.Holds,Tm.run_inst] at e
  | @instType n Γ H p L σ _ inc i =>
    rw [Tm.Holds,Tm.run_types]
    apply i (show Good (Ty.instantiate σ ρ) from fun j => (σ j).inhabited h)
      (show Fits Γ (Ty.instantiate σ ρ) v from fun j => by rw [← Ty.denote_sub]; exact g j)
    intro q l
    have e := k _ (inc (List.mem_map_of_mem (f := fun q => Tm.types q σ) l))
    rwa [Tm.Holds,Tm.run_types] at e
  | etaAx t =>
    apply (Tm.holds_eq ..).mpr
    simp only [Tm.run,Tm.run_wk]
    exact ((arr_mem ..).mp (t.mem h g)).1.symm
  | selectAx t u _ i => exact selectWith_ax M (ρ.covers _) (t.mem h g) (u.mem h g) (i h g k)
  | infinityAx => exact Tm.holds_infinity h g
  | @define n Γ H t a q j _ _ i =>
    have e := i h (g.more (j.mem h g)) ((k.wk _).add
      ((Tm.holds_eq ..).mpr (Tm.run_wk t ρ v _).symm))
    rwa [Tm.Holds,Tm.run_wk] at e
  | @typedef n Γ H p a x q t u _ _ _ i j =>
    obtain ⟨d,r,s,l⟩ := Sets.typedef M (p := p.run ρ v) (u.mem h g) (i h g k)
    obtain ⟨a',b',c',d'⟩ := Extension.realize t h g l
    have f : Assume (H.map Extension.old) (Extension.expand ρ d) (push r (push s v)) := by
      intro w m
      obtain ⟨y,o,rfl⟩ := List.mem_map.mp m
      rw [Tm.Holds,Extension.old_run]
      exact k _ o
    have e := j a' b' ((f.add d').add c')
    rwa [Tm.Holds,Extension.old_run] at e

/-- Weakening, contraction and exchange use ordinary inclusion of hypothesis lists. -/
theorem Derives.weaken {L : List (Tm n)} (d : Derives Γ H p) (j : H ⊆ L) : Derives Γ L p := by
  have ident {m : ℕ} (t : Tm m) : t.types Ty.var = t := by
    have e (a : Ty) : a.sub Ty.var = a := by induction a <;> simp_all only [Ty.sub]
    induction t <;> simp only [Tm.types, *]
  have ctx : Ty.sub Ty.var ∘ Γ = Γ := by
    funext i
    change (Γ i).sub Ty.var = Γ i
    induction Γ i <;> simp_all only [Ty.sub]
  have map : (H.map fun q => q.types Ty.var) = H := by simp [ident]
  have u := Derives.instType Ty.var d (show (H.map fun q => q.types Ty.var) ⊆ L from map.symm ▸ j)
  rwa [ctx,ident] at u

theorem Derives.symm (d : Derives Γ H (.eq x y)) : Derives Γ H (.eq y x) := by
  cases d.typed with
  | eq i _ => exact .eqMp (.mkComb (.eq _) i i d (.refl i)) (.refl i)

namespace Examples

/-- Choice at a singleton, polymorphic in the element type. -/
def singleton (a : Ty) : Tm 1 := .lam a (.eq (.var 0) (.var 1))
def unitCtx (a : Ty) : Context 1 := fun _ => a

theorem selectUnique (a : Ty) :
    Derives (unitCtx a) [] (.eq (.app (.select a) (singleton a)) (.var 0)) := by
  have x : Typed (unitCtx a) (.var 0) a := .var 0
  have i : Typed (push a (unitCtx a)) (.eq (.var 0) (.var 1)) .bool := .eq (.var 0) (.var 1)
  have u : Derives (unitCtx a) [] (.app (singleton a) (.var 0)) :=
    .eqMp (Derives.beta i x).symm (.refl x)
  have t := Derives.selectAx (.lam i) x u
  exact .eqMp (.beta i (.app (.select a) (.lam i))) t

/-- Instantiate the type variable at a function space and its term at identity. -/
def identity : Tm 0 := .lam .bool (.var 0)
def endo := Ty.arr .bool .bool
def selected : Tm 0 :=
  .eq (.app (.select endo) (.lam endo (.eq (.var 0) identity.wk))) identity

theorem checked : Derives Fin.elim0 [] selected := by
  have u : Derives (unitCtx endo) []
      (.eq (.app (.select endo) (singleton endo)) (.var 0)) :=
    .instType (fun _ => endo) (selectUnique (.var 0)) (List.Subset.refl _)
  exact .inst (fun _ => identity) (fun _ => .lam (.var 0)) u (List.Subset.refl _)

/-- The two orientations of an equation entail one another under assumptions. -/
theorem reverse (i : Typed Γ x a) (j : Typed Γ y a) :
    Derives Γ H (.eq (.eq x y) (.eq y x)) :=
  .deductAntisym (Derives.assume (.eq i j) (.head _)).symm (Derives.assume (.eq j i) (.head _)).symm

end Examples

open Reflection.FirstOrder (Ops concrete)
open Reflection.FirstOrder.Applying (Witness)
open Projection.Representation (linked_iff linked_true)

def model {A : Type} {o : Ops A} {z} (h : Witness o z) : Model := ⟨_,_,_,h.selection⟩

/-- Sound in every callable set witness, including the shared linked interpretation. -/
theorem Derives.callable (d : Derives Γ H p) {A : Type} {o : Ops A} {z} (i : Witness o z)
    {θ : Val (model i)} {w : Env (model i) n} (h : Good θ) (g : Fits Γ θ w) (k : Assume H θ w) :
    p.Holds θ w := d.valid h g k

/-- Compile the conclusion into the membership language with explicit slots.
The hypotheses specify exactly which parameters its finite code reads. -/
theorem Derives.formula (d : Derives Γ H p) (r : Fin n → Fin m) (c : Tm.Slot → Exp m)
    (w : Env M m) (h : Good ρ) (g : Fits Γ ρ (w ∘ r)) (k : Assume H ρ (w ∘ r))
    (slots : ∀ s ∈ p.slots, (c s).run M w = s.read ρ) :
    (Exp.mem .nil (p.emit r c)).code.trueAt M.e w := by
  apply (Test.spec ..).mpr
  change M.e M.nil ((p.emit r c).run M w)
  rw [Tm.emit_run _ _ _ ρ _ slots]
  exact d.valid h g k

theorem consistent : ¬ Derives Fin.elim0 [] (.bot : Tm 0) := by
  intro d
  obtain ⟨_,z,i,_⟩ := (linked_iff concrete).mp linked_true
  let θ : Val (model i) := standard _ (fun _ => (model i).prop)
  have h : Good θ := fun _ => ⟨_,(model i).proof_type True⟩
  exact Tm.not_bot θ Fin.elim0 (d.callable i h (fun j => j.elim0) (by intro p e; cases e))

namespace Examples
open Tm

/-- A local constant is distinguished from the bound argument of its definition. -/
theorem localIdentity : Derives Fin.elim0 []
    (.someIn endo (.eq (.app (.var 0) top) top)) := by
  let G := push endo (Fin.elim0 : Context 0)
  let l : List (Tm 1) := [.eq (.var 0) identity.wk]
  have i : Typed (Fin.elim0 : Context 0) identity endo := .lam (.var 0)
  have e : Derives G l (.eq (.var 0) identity.wk) :=
    .assume (.eq (.var 0) i.wk) (.head _)
  have beta : Derives G l (.eq (.app identity.wk top) top) :=
    .beta (a := .bool) (.var 0) .top
  have j : Derives G l (.eq (.app (.var 0) top) (.app identity.wk top)) :=
    .mkComb (.app .bool .bool) (.var 0) .top e (.refl .top)
  have t : Typed (push endo G) (.eq (.app (.var 0) top) top) .bool :=
    .eq (.app (.var 0) .top) .top
  exact .define i (.someIn (.eq (.app (.var 0) .top) .top))
    (.selectAx (.lam t) (.var 0) (.eqMp (Derives.beta t (.var 0)).symm (j.trans beta)))

/-- A witnessed predicate is the fixed-point set of an endomorphism. -/
def predicateCtx := push (Ty.arr (.var 0) .bool) (unitCtx (.var 0))
def hit : Tm 2 := .app (.var 0) (.var 1)
def fixedBy (a : Ty) : Tm 3 := .eq (.var 1) (.lam a (.eq (.app (.var 1) (.var 0)) (.var 0)))
def fixedSet : Tm 2 := .someIn (.arr (.var 0) (.var 0)) (fixedBy (.var 0))

private def extended := Extension.context predicateCtx (.var 0)
private def laws : List (Tm 4) :=
  [Extension.cancel,Extension.range (.var 0) (.var 0),Extension.old hit]
private def projector : Tm 4 :=
  .lam (.var 1) (.app (.var 2) (.app (.var 1) (.var 0)))
private def property : Tm 5 :=
  .eq (.var 3) (.lam (.var 1) (.eq (.app (.var 1) (.var 0)) (.var 0)))

theorem fixedSet_checked : Derives predicateCtx [hit] fixedSet := by
  have t : Typed predicateCtx (.var 0) (.arr (.var 0) .bool) := .var 0
  have i : Typed predicateCtx (.var 1) (.var 0) := .var 1
  have q : Typed predicateCtx fixedSet .bool :=
    .someIn (.eq (.var 1) (.lam (.eq (.app (.var 1) (.var 0)) (.var 0))))
  apply Derives.typedef t i q (.assume (.app t i) (.head _))
  have e : Derives extended laws (Extension.range (.var 0) (.var 0)) :=
    .assume (Extension.range_type t) (.tail _ (.head _))
  have η : Derives extended laws (.eq (.lam (.var 1) (.app (.var 3) (.var 0))) (.var 2)) :=
    Derives.etaAx (Γ := extended) (H := laws) (f := .var 2) (a := .var 1) (b := .bool) (.var 2)
  let D := push (Ty.var 1) extended
  let L := laws.map Tm.wk
  have j : Typed extended projector (.arr (.var 1) (.var 1)) :=
    .lam (.app (.var 2) (.app (.var 1) (.var 0)))
  have k : Typed (push (.arr (.var 1) (.var 1)) extended) property .bool :=
    .eq (.var 3) (.lam (.eq (.app (.var 1) (.var 0)) (.var 0)))
  have b : Derives D L (.eq (.app projector.wk (.var 0)) (.app (.var 2) (.app (.var 1) (.var 0)))) :=
    .beta (a := .var 1) (.app (.var 3) (.app (.var 2) (.var 0))) (.var 0)
  have u : Derives extended laws (property.plug projector) :=
    (η.symm.trans e).trans (Derives.abs
      (.mkComb (.eq (.var 1)) (.app j.wk (.var 0)) (.var 0) b (.refl (.var 0)))).symm
  exact Derives.selectAx (.lam k) j (.eqMp (Derives.beta k j).symm u)

end Examples

end Hstar.Observation.Completion.HOL
