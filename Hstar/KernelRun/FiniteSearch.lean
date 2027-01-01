module

public import Hstar.KernelRun.Tape
import Hstar.KernelQuote.Frontier
import Hstar.KernelQuote.Selectors

/-! # Deciding a finite round of proof search by pure reduction

A round tries all trees of bounded depth and gives each check a bounded
number of steps. Growing both bounds together eventually finds any witness.
-/

@[expose] public section
namespace Hstar.KernelRun.FiniteSearch
open KernelQuote ClosedLambda
local infixl:70 " ▹ " => Term.app
local notation "T" => Term.k
local notation "F" => (Term.k ▹ Term.identity)
local notation "Q" => Term.quoteTree

/-! ## Raw reduction of the existing scoped compiler -/

private theorem beta {n : Nat} (b : Expr (Fin (n + 1))) (ρ : Fin n → Term) (x : Term) :
    Reduces (b.bindFin.eval ρ ▹ x) (b.eval (Fin.cases x ρ)) := by
  unfold Expr.bindFin
  refine (Nameless.beta_step ..).trans ?_
  rw [Table.substitute_rename]
  have eq : Expr.extend ρ x ∘ LambdaKappa.unbind = Fin.cases x ρ := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [eq]

private theorem one (b : Expr (Fin 1)) (x : Term) :
    Reduces (b.bindFin.closeFin ▹ x) (b.eval (Fin.cases x Fin.elim0)) := by
  rw [Expr.closeFin,Expr.close,Table.substitute_rename]
  rw [show (Empty.elim ∘ Fin.elim0 : Fin 0 → Term) = Fin.elim0 from funext fun i => i.elim0]
  exact beta ..

private theorem two (b : Expr (Fin 2)) (x y : Term) :
    Reduces (b.bindFin.bindFin.closeFin ▹ x ▹ y)
      (b.eval (Fin.cases y (Fin.cases x Fin.elim0))) :=
  ((one _ _).app_left _).trans (beta ..)

private theorem three (b : Expr (Fin 3)) (x y z : Term) :
    Reduces (b.bindFin.bindFin.bindFin.closeFin ▹ x ▹ y ▹ z)
      (b.eval (Fin.cases z (Fin.cases y (Fin.cases x Fin.elim0)))) :=
  ((two ..).app_left _).trans (beta ..)

private theorem four (b : Expr (Fin 4)) (x y z w : Term) :
    Reduces (b.bindFin.bindFin.bindFin.bindFin.closeFin ▹ x ▹ y ▹ z ▹ w)
      (b.eval (Fin.cases w (Fin.cases z (Fin.cases y (Fin.cases x Fin.elim0))))) :=
  ((three ..).app_left _).trans (beta ..)

private theorem node (x y z f : Term) :
    Reduces (.quotedNode ▹ x ▹ y ▹ z ▹ f) (f ▹ x ▹ y) :=
  ((Expr.abstract_apply_three ..).app_left _).trans (Expr.abstract_apply ..)

private theorem leafCase {n : Nat} {ρ : Fin n → Term} {t : Expr (Fin n)}
    (z : Expr (Fin n)) (b : Expr (Fin (n + 2))) (r : Reduces (t.eval ρ) (Q .leaf)) :
    Reduces ((Expr.treeCase t z b).eval ρ) (z.eval ρ) :=
  ((r.app_left _).app_left _).trans (.single (.k ..))

private theorem nodeCase {n : Nat} {ρ : Fin n → Term} {t : Expr (Fin n)}
    (z : Expr (Fin n)) (b : Expr (Fin (n + 2))) {a c : QuotedTree}
    (r : Reduces (t.eval ρ) (Q (.node a c))) :
    Reduces ((Expr.treeCase t z b).eval ρ) (b.eval (Fin.cases (Q c) (Fin.cases (Q a) ρ))) :=
  ((r.app_left _).app_left _).trans ((node ..).trans (((beta ..).app_left _).trans (beta ..)))

private theorem reads (x : QuotedTree) (ρ : Fin 2 → Term) (h : ρ 0 = Q x) (r : Reg) :
    Reduces (r.lower.eval ρ) (Q (r.get x)) := by
  induction r with
  | input => rw [Reg.lower,Expr.eval,h,Reg.get]
  | lit => exact .refl
  | pair a b i j => exact (i.app_right _).app j
  | left t i =>
    rw [Reg.lower,Reg.get]
    cases k : t.get x with
    | leaf => rw [k] at i; exact leafCase _ _ i
    | node a b => rw [k] at i; exact nodeCase _ _ i
  | right t i =>
    rw [Reg.lower,Reg.get]
    cases k : t.get x with
    | leaf => rw [k] at i; exact leafCase _ _ i
    | node a b => rw [k] at i; exact nodeCase _ _ i
  | branch t z n i j k =>
    rw [Reg.lower,Reg.get]
    cases e : t.get x with
    | leaf =>
      rw [e] at i
      rw [ite_eq_left rfl]
      exact (leafCase _ _ i).trans j
    | node a b =>
      rw [e] at i
      rw [ite_eq_right (by simp)]
      refine (nodeCase _ _ i).trans ?_
      rw [Table.substitute_rename]
      exact k

private def answer (r : Term) : Signal → Term
  | .accept => T
  | .reject => F
  | .resume y => r ▹ Q y

private theorem step (x : QuotedTree) (ρ : Fin 2 → Term) (h : ρ 0 = Q x) (b : Block) :
    Reduces ((b.lower T F).eval ρ) (answer (ρ 1) (b.step x)) := by
  induction b with
  | accept | reject => exact .refl
  | jump z => exact (reads x ρ h z).app_right _
  | branch t z n i j =>
    rw [Block.lower,Block.step]
    have r := reads x ρ h t
    cases e : t.get x with
    | leaf =>
      rw [e] at r
      rw [ite_eq_left rfl]
      exact (leafCase _ _ r).trans i
    | node a b =>
      rw [e] at r
      rw [ite_eq_right (by simp)]
      refine (nodeCase _ _ r).trans ?_
      rw [Table.substitute_rename]
      exact j

def tick (b : Block) := Expr.closeFin (b.lower T F).bindFin.bindFin

def fuel (b : Block) : ℕ → Term
  | 0 => T ▹ F
  | n + 1 => tick b ▹ fuel b n

def bit (b : Bool) := if b then T else F

theorem fuel_run (b : Block) (n : ℕ) (x : QuotedTree) :
    Reduces (fuel b n ▹ Q x) (bit (b.run n x)) := by
  induction n generalizing x with
  | zero => exact .single (.k ..)
  | succ n ih =>
    refine (two (b.lower T F) (fuel b n) (Q x)).trans ((step x _ rfl b).trans ?_)
    rw [Block.run]
    cases b.step x with
    | accept | reject => exact .refl
    | resume y => exact ih y

/-! ## Reducing the fixed point and the tape adapter -/

/-- The residual term after the first unfolding of the fixed-point combinator Y. -/
def recur (f : Term) := Term.selfApply ▹ (.b ▹ f ▹ .selfApply)

theorem start (f : Term) : Reduces (.leastFixedPoint ▹ f) (recur f) :=
  Expr.abstract_apply _ Empty.elim _

theorem unfold (f : Term) : Reduces (recur f) (f ▹ recur f) :=
  (Hstar.w_apply ..).trans (((identity_apply _).app_left _).trans (Hstar.b_apply ..))

theorem tape (x : QuotedTree) : Reduces (Wire.tape ▹ Q x) (Q (Wire.word (Wire.bits x))) := by
  let r := recur Wire.walk
  have aux (a : QuotedTree) (l : List Bool) :
      Reduces (r ▹ Q a ▹ Q (Wire.word l)) (Q (Wire.word (Wire.bits a ++ l))) := by
    induction a generalizing l with
    | leaf =>
      refine (((unfold Wire.walk).app_left _).app_left _).trans ((three ..).trans ?_)
      exact .single (.k ..)
    | node a b i j =>
      refine (((unfold Wire.walk).app_left _).app_left _).trans ((three ..).trans ?_)
      refine (node ..).trans ((four ..).trans ?_)
      simp only [Wire.bits,List.cons_append,List.append_assoc]
      exact Reduces.app_right (Wire.cons true) (((j l).app_right _).trans (i _))
  refine (one ..).trans ((((start Wire.walk).app_left _).app_left _).trans ?_)
  have h := aux x []
  rw [List.append_nil] at h
  exact h

/-! ## Bounded existential quantification over whole witnesses -/

def depth : QuotedTree → ℕ
  | .leaf => 0
  | .node l r => max (depth l) (depth r) + 1

def Hit (n : ℕ) (P : QuotedTree → Prop) := ∃ t, depth t ≤ n ∧ P t

private theorem hit_next (n : ℕ) (P : QuotedTree → Prop) :
    Hit (n + 1) P ↔ P .leaf ∨ Hit n (fun x => Hit n (fun y => P (.node x y))) := by
  constructor
  · rintro ⟨_|⟨x,y⟩,d,a⟩
    · exact .inl a
    have h := max_le_iff.mp (Nat.le_of_succ_le_succ d)
    exact .inr ⟨x,h.1,y,h.2,a⟩
  rintro (a|⟨x,i,y,j,k⟩)
  · exact ⟨.leaf,Nat.zero_le _,a⟩
  exact ⟨.node x y,Nat.succ_le_succ (max_le i j),k⟩

open Classical in
noncomputable def mark (P : Prop) := if P then T else F

private theorem choose (p q : Prop) (x y : Term)
    (i : Reduces x (mark p)) (j : Reduces y (mark q)) :
    Reduces (x ▹ T ▹ y) (mark (p ∨ q)) := by
  refine ((i.app_left T).app j).trans ?_
  by_cases h : p
  · simp only [mark,h,ite_true,true_or]
    exact .single (.k ..)
  rw [or_iff_right h]
  simp only [mark,h,ite_false]
  exact .head (.app_left (.k ..) _) (identity_apply _)

/-- Try the leaf, then all ordered pairs from the previous round.
Composition keeps each proposed witness intact across the checker. -/
def grow := Expr.closeFin
  (v0 ⋆ .const T ⋆ .const T ⋆
    (v1 ⋆ (.const .b ⋆ v1 ⋆ (.const .b ⋆ (.const .b ⋆ v0) ⋆ .const .quotedNode)))).bindFin.bindFin

def forest : ℕ → Term
  | 0 => .c ▹ .identity ▹ T
  | n + 1 => grow ▹ forest n

theorem scan (n : ℕ) (check : Term) (P : QuotedTree → Prop)
    (r : ∀ x, Reduces (check ▹ Q x) (mark (P x))) :
    Reduces (forest n ▹ check) (mark (Hit n P)) := by
  induction n generalizing check P with
  | zero =>
    have a : Hit 0 P ↔ P .leaf := by
      constructor
      · rintro ⟨_|⟨x,y⟩,h,d⟩
        · exact d
        simp [depth] at h
      intro h
      exact ⟨.leaf,le_rfl,h⟩
    rw [a]
    exact (Hstar.c_apply ..).trans (((identity_apply _).app_left _).trans (r .leaf))
  | succ n ih =>
    rw [hit_next]
    let e := forest n
    let pair := (Term.b ▹ check).comp .quotedNode
    refine (two _ e check).trans ?_
    change Reduces (check ▹ T ▹ T ▹ (e ▹ (e.comp pair))) _
    refine choose _ _ _ _ (r .leaf) (ih _ _ ?_)
    intro x
    refine (Hstar.b_apply ..).trans (ih _ _ ?_)
    intro y
    exact ((Hstar.b_apply ..).app_left _).trans ((Hstar.b_apply ..).trans (r (.node x y)))

/-! ## One budget for both the witness and the computation -/

/-- The initializer maps each proof tree to the starting register. -/
def Initializes (p : Term) (state : QuotedTree → QuotedTree) :=
  ∀ w, Reduces (p ▹ Q w) (Q (state w))

def Found (b : Block) (state : QuotedTree → QuotedTree) (n : ℕ) :=
  Hit n fun w => b.run n (state w) = true

theorem round (b : Block) {p : Term} {state : QuotedTree → QuotedTree}
    (init : Initializes p state) (n : ℕ) :
    Reduces (forest n ▹ ((fuel b n).comp p)) (mark (Found b state n)) := by
  apply scan
  intro w
  refine (Hstar.b_apply ..).trans (((init w).app_right _).trans ?_)
  have h := fuel_run b n (state w)
  cases e : b.run n (state w) <;> rw [e] at h <;> simpa [mark,bit] using h

private theorem more (b : Block) (x : QuotedTree) {m n : ℕ} (h : m ≤ n)
    (k : b.run m x = true) : b.run n x = true := by
  induction m generalizing n x with
  | zero => contradiction
  | succ m ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Block.run] at k ⊢
      cases e : b.step x <;> rw [e] at k
      · contradiction
      exact ih _ (Nat.le_of_succ_le_succ h) k

theorem eventually (b : Block) (state : QuotedTree → QuotedTree) :
    (∃ n, Found b state n) ↔ ∃ w, b.Accepts (state w) := by
  constructor
  · rintro ⟨n,w,_,r⟩
    exact ⟨w,(b.accepted _).mpr ⟨n,r⟩⟩
  rintro ⟨w,h⟩
  obtain ⟨n,k⟩ := (b.accepted _).mp h
  exact ⟨max (depth w) n,w,le_max_left ..,more b _ (le_max_right ..) k⟩

/-- Start a tree machine directly on a goal and a proposed proof. -/
def input (m : Machine) (g : QuotedTree) := m.boot.comp (.quotedNode ▹ Q g)

theorem boot (m : Machine) (t : QuotedTree) : Reduces (m.boot ▹ Q t) (Q (m.init.get t)) :=
  (two ..).trans (reads t _ rfl _)

theorem input_run (m : Machine) (g : QuotedTree) :
    Initializes (input m g) (fun w => m.init.get (.node g w)) :=
  fun w => (Hstar.b_apply ..).trans (boot m (.node g w))

/-- Use the same tape serialization as the kernel driver. -/
def request (m : Machine) (g : QuotedTree) :=
  m.boot.comp (Wire.tape.comp (.quotedNode ▹ Q g))

theorem request_run (m : Machine) (g : QuotedTree) :
    Initializes (request m g) (fun w => m.init.get (Wire.word (Wire.bits (.node g w)))) :=
  fun w => (Hstar.b_apply ..).trans
    ((Reduces.app_right _ ((Hstar.b_apply ..).trans (tape (.node g w)))).trans (boot ..))

end Hstar.KernelRun.FiniteSearch
