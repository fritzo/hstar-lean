module

public import Hstar.HOL.Retraction
public import Hstar.HOL.Presentation
public import Hstar.Projection.ListTransfer

/-! # Short observations of simple type theory

Transfer first gives a packed membership assertion. Arithmetic uses the
linked numeral decoder in every model. For local equations a separating
interpretation determines which finite equational derivation to replay.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.HOL
open Projection Representation Reflection Work Sets
open Hstar.Membership Hstar.Membership.Relations
open Projection.CIC (Model Exp Env push)
variable {n : ℕ} {Γ : Context n} {H : List (Tm n)} {p : Tm n}

/-- Read the transferred proof as a first-order consequence in the same bundle. -/
theorem unpack (t : Proves bundle (truth (target Γ H p))) :
    Proves bundle (FirstOrder.claim (FirstOrder.Applying.conclusion (statement Γ H p))) := by
  have k : Unified.exchange.map Schema.Clause.family ⊆ bundle := fun _ m => List.mem_append_right _ m
  apply (FirstOrder.Key.derive_iff (Arithmetic.core_in base) _).mp
  apply Proves.fire (k (.tail _ (.head _))) (fun _ => target Γ H p)
  exact fun _ i => (List.mem_singleton.mp i).symm ▸ t

theorem combine {a b : FirstOrder.Form 0} (i : Proves (Arithmetic.theory linked) (FirstOrder.claim a))
    (j : Proves (Arithmetic.theory linked) (FirstOrder.claim b)) :
    Proves (Arithmetic.theory linked) (FirstOrder.claim (a.meet b)) := by
  have k := Arithmetic.core_in linked
  apply (FirstOrder.claim_read k _).mpr
  exact (Work.reads k).logic.pair ((FirstOrder.claim_read k _).mp i)
    ((FirstOrder.claim_read k _).mp j)

theorem interpret (t : Proves bundle (truth (target Γ H p))) {z : Completion}
    (h : FirstOrder.Applying.Witness FirstOrder.concrete z) :
    holds (model h).e (statement Γ H p) :=
  ((FirstOrder.Applying.conclusion_iff _ _).mp
    (FirstOrder.claim_iff.mp ((unpack t).sound certified))).2 z h

namespace Numbers
open Tm
local notation "N" => Ty.ind
local notation "B" => Ty.bool
local notation "V" => Tm.var
local infixl:70 " @ₜ " => Tm.app
def pred := Ty.arr N B
def bin (a : Ty) := Ty.arr N (.arr N a)

/-- Slots in order are strict comparison, addition, multiplication, successor, zero. -/
def ctx : Context 5 :=
  push (bin B) (push (bin N) (push (bin N) (push (.arr N N) (push N Fin.elim0))))

def implies (p q : Tm n) := Tm.eq (both p q) p

theorem implies_iff {p q : Tm n} {M : Model} {ρ : Val M} {v : Env M n}
    (i : Typed Γ p B) (j : Typed Γ q B) (h : Good ρ) (g : Fits Γ ρ v) :
    (implies p q).Holds ρ v ↔ (p.Holds ρ v → q.Holds ρ v) := by
  rw [implies,holds_eq,bool_eq M ((Typed.both i j).mem h g) (i.mem h g)]
  change ((both p q).Holds ρ v ↔ p.Holds ρ v) ↔ _
  rw [holds_both i j h g]
  exact ⟨fun e a => (e.mpr a).2,fun f => ⟨And.left,fun a => ⟨a,f a⟩⟩⟩

/-- A predicate is progressive if all smaller cases imply the current case. -/
def prior : Tm 7 := all N (implies (V 3 @ₜ V 0 @ₜ V 1) (V 2 @ₜ V 0))
def progress : Tm 5 := .lam pred (all N (implies prior (V 1 @ₜ V 0)))
def full : Tm 5 := .lam pred (.eq (V 0) (.lam N top))
def inductionLaw : Tm 5 := .eq progress full

def expr : Poly → Tm 7
  | .x => V 0
  | .y => V 1
  | .zero => V 6
  | .succ a => V 5 @ₜ expr a
  | .twice a => V 3 @ₜ expr a @ₜ expr a
  | .square a => V 4 @ₜ expr a @ₜ expr a
  | .add a b => V 3 @ₜ expr a @ₜ expr b
  | .mul a b => V 4 @ₜ expr a @ₜ expr b

def check (a : Identity) : Tm 7 :=
  let e := Tm.eq (expr a.lhs) (expr a.rhs)
  if a.equal then e else neg e

def property (a : Identity) : Tm 5 := .lam N (all N (check a))
def premises (a : Identity) := [inductionLaw,progress @ₜ property a]
def goal (a : Identity) : Tm 5 := .eq (property a) (.lam N top)

theorem prior_type : Typed (push N (push pred ctx)) prior B :=
  .all (.eq (.both (.app (.app (.var 3) (.var 0)) (.var 1)) (.app (.var 2) (.var 0)))
    (.app (.app (.var 3) (.var 0)) (.var 1)))

theorem progress_type : Typed ctx progress (.arr pred B) :=
  .lam (.all (.eq (.both prior_type (.app (.var 1) (.var 0))) prior_type))

theorem expr_type (a : Poly) : Typed (push N (push N ctx)) (expr a) N := by
  induction a with
  | x => exact .var 0
  | y => exact .var 1
  | zero => exact .var 6
  | succ _ i => exact .app (.var 5) i
  | twice _ i => exact .app (.app (.var 3) i) i
  | square _ i => exact .app (.app (.var 4) i) i
  | add _ _ i j => exact .app (.app (.var 3) i) j
  | mul _ _ i j => exact .app (.app (.var 4) i) j

theorem check_type (a : Identity) : Typed (push N (push N ctx)) (check a) B := by
  have i := Typed.eq (expr_type a.lhs) (expr_type a.rhs)
  unfold check
  split
  · exact i
  exact i.neg

theorem property_type (a : Identity) : Typed ctx (property a) pred := .lam (.all (check_type a))

theorem induction_type : Typed ctx inductionLaw B :=
  .eq progress_type (.lam (.eq (.var 0) (.lam Typed.top)))

/-- The arithmetic library supplies induction and the step, separately. -/
theorem checked (a : Identity) : Derives ctx (premises a) (goal a) := by
  have i := property_type a
  have j : Derives ctx (premises a) (.eq (progress @ₜ property a) (full @ₜ property a)) :=
    .mkComb (.app pred B) progress_type i (.assume induction_type (.head _)) (.refl i)
  have k := Derives.eqMp j (.assume (.app progress_type i) (.tail _ (.head _)))
  exact .eqMp (.beta (.eq (.var 0) (.lam Typed.top)) i) k


variable (M : Model)
def val := standard M (fun _ => M.nat)
theorem good : Good (val M) := fun _ => ⟨_,M.natural.1.1⟩

def op (f : M.A → M.A → M.A) := M.lam M.nat fun x => M.lam M.nat (f x)
def below (x y : M.A) := M.proof (M.e x y)

def env := push (op M (below M)) (push (op M M.add) (push (op M M.mul)
  (push (M.lam M.nat M.succ) (push M.nil Fin.elim0))))

def Represents (f : M.A → M.A → M.A) (t : Exp 2) :=
  ∀ x y, t.run M (push y (push x Fin.elim0)) = f x y

variable {M} {f : M.A → M.A → M.A} {t : Exp 2} {x y : M.A}

def OpSpec (M : Model) (f : M.A → M.A → M.A) (b : M.A) :=
    M.e (op M f) (arr M M.nat (arr M M.nat b)) ∧
    ∀ x, M.e x M.nat → ∀ y, M.e y M.nat → M.app (M.app (op M f) x) y = f x y

theorem op_spec (h : Represents M f t) {b : M.A}
    (i : ∀ x, M.e x M.nat → ∀ y, M.e y M.nat → M.e (f x y) b) :
    OpSpec M f b := by
  have e : f = fun x y => t.run M (push y (push x Fin.elim0)) :=
    funext fun x => funext fun y => (h x y).symm
  have r : M.ok (Graph (fun x => M.lam M.nat (f x))) := by
    rw [e]
    exact (Exp.lam (.data .nat .nil) t).named M Fin.elim0
  have s (x) : M.ok (Graph (f x)) := by
    rw [e]
    exact t.named M (push x Fin.elim0)
  refine ⟨lambda M r (fun x j => lambda M (s x) (i x j)),fun x j y k => ?_⟩
  rw [op,M.beta r j,M.beta (s x) k]

variable (M)
theorem compare_spec : OpSpec M (below M) M.prop := op_spec (M := M) (f := below M)
  (t := .proof (Exp.mem (.var 1) (.var 0))) (fun _ _ => rfl)
  (b := M.prop) (fun _ _ _ _ => M.proof_type _)
theorem plus_spec : OpSpec M M.add M.nat := op_spec (M := M) (f := M.add)
  (t := .add (.var 1) (.var 0)) (fun _ _ => rfl)
  (b := M.nat) (fun _ i _ j => (M.add_ok i j).1)
theorem times_spec : OpSpec M M.mul M.nat := op_spec (M := M) (f := M.mul)
  (t := .mul (.var 1) (.var 0)) (fun _ _ => rfl)
  (b := M.nat) (fun _ i _ j => (M.mul_ok i j).1)

theorem inc_named : M.ok (Graph M.succ) := (Exp.succ (.var 0)).named M Fin.elim0

theorem fits : Fits ctx (val M) (env M) :=
  Fin.cases (compare_spec M).1 (Fin.cases (plus_spec M).1 (Fin.cases (times_spec M).1
    (Fin.cases (lambda M (inc_named M) (fun _ i => M.successor i))
      (Fin.cases M.natural.1.1 (fun i => i.elim0)))))

variable {M} {P : M.A}
def At (M : Model) (P y : M.A) := TrueAt M (M.app P y)
def Progressive (M : Model) (P : M.A) :=
  ∀ y, M.e y M.nat → (∀ z, M.e z M.nat → M.e z y → At M P z) → At M P y

theorem progressive (i : M.e P (arr M M.nat M.prop)) :
    TrueAt M (M.app (progress.run (val M) (env M)) P) ↔ Progressive M P := by
  let r := (fits M).more (a := pred) i
  have a : Typed (push N (push pred ctx)) (V 1 @ₜ V 0) B := .app (.var 1) (.var 0)
  have b := Typed.eq (Typed.both prior_type a) prior_type
  change TrueAt M (M.app (M.lam _ _) _) ↔ _
  rw [M.beta (Tm.named (all N (implies prior (V 1 @ₜ V 0))) (val M) (env M))
    (show M.e P (pred.denote (val M)) from i)]
  refine (holds_all b (good M) r).trans (forall_congr' fun y => imp_congr_right fun j => ?_)
  have g := r.more (a := N) j
  refine (implies_iff prior_type a (good M) g).trans ?_
  refine imp_congr ?_ Iff.rfl
  have k : Typed (push N (push N (push pred ctx))) (V 3 @ₜ V 0 @ₜ V 1) B :=
    .app (.app (.var 3) (.var 0)) (.var 1)
  have l : Typed (push N (push N (push pred ctx))) (V 2 @ₜ V 0) B := .app (.var 2) (.var 0)
  refine (holds_all (.eq (.both k l) k) (good M) g).trans ?_
  refine forall_congr' fun z => imp_congr_right fun m => ?_
  refine (implies_iff k l (good M) (g.more m)).trans ?_
  refine imp_congr ?_ Iff.rfl
  change TrueAt M (M.app (M.app (op M (below M)) z) y) ↔ M.e z y
  rw [(compare_spec M).2 z m y j,below,Sets.truth]


def universal : Tm 5 := .lam N top

theorem total (i : M.e P (arr M M.nat M.prop)) :
    P = universal.run (val M) (env M) ↔ ∀ y, M.e y M.nat → At M P y := by
  have j : M.e (universal.run (val M) (env M)) (arr M M.nat M.prop) :=
    (Typed.lam (a := N) Typed.top).mem (good M) (fits M)
  have t (y) (k : M.e y M.nat) : At M (universal.run (val M) (env M)) y := by
    change TrueAt M (M.app (M.lam M.nat _) y)
    rw [M.beta (top.named (val M) (env M)) k]
    exact holds_top ..
  refine ⟨fun e => e.symm ▸ t,fun h => Sets.ext M i j fun y k => ?_⟩
  exact (bool_eq M (apply_mem M i k) (apply_mem M j k)).mpr (iff_of_true (h y k) (t y k))

theorem foundation (u : Progressive M P) (y) (j : M.e y M.nat) : At M P y := by
  have r : M.ok (fun x _ => M.e x M.nat ∧ ¬At M P x) :=
    ((Exp.mem (.var 0) (.data .nat .nil)).conj
      (Exp.mem .nil (.app (.var 1) (.var 0))).neg).named M (push P Fin.elim0)
  obtain ⟨s,h⟩ := M.cuts (p := fun x => M.e x M.nat ∧ ¬At M P x) r (fun _ k => k.1)
  by_contra ne
  obtain ⟨x,i,k⟩ := M.zfc.foundation s ⟨y,(h y).mpr ⟨j,ne⟩⟩
  obtain ⟨m,n⟩ := (h x).mp i
  exact n (u x m fun z a b => by
    by_contra l
    exact k z ((h z).mpr ⟨a,l⟩) b)

theorem induction_holds (M : Model) : inductionLaw.Holds (val M) (env M) := by
  have i := progress_type.mem (good M) (fits M)
  have j : Typed ctx full (.arr pred B) := .lam (.eq (.var 0) (.lam Typed.top))
  have k := j.mem (good M) (fits M)
  apply (holds_eq ..).mpr
  apply Sets.ext M (a := pred.denote (val M)) (b := M.prop) i k
  intro P g
  apply (bool_eq M (apply_mem M (a := pred.denote (val M)) i g)
    (apply_mem M (a := pred.denote (val M)) k g)).mpr
  rw [progressive (M := M) (P := P) g]
  change _ ↔ TrueAt M (M.app (M.lam (pred.denote (val M)) _) P)
  rw [M.beta (Tm.named (.eq (V 0) (.lam N top)) (val M) (env M)) g]
  refine Iff.trans ?_ (Sets.truth ..).symm
  change Progressive M P ↔ P = universal.run (val M) (env M)
  rw [total g]
  exact ⟨foundation,fun a y b _ => a y b⟩

open FirstOrder.Applying (Witness edge Data)
variable {A : Type} {o : FirstOrder.Ops A} {z d : A}

theorem evaluate (h : Witness o z) (r : Link o z d (model h).nat)
    {x y : Data o z} (i : edge o z x (model h).nat) (j : edge o z y (model h).nat) (t : Poly) :
    let M := model h
    let u : Env M 7 := push x (push y (env M))
    M.e ((expr t).run (val M) u) M.nat ∧
      t.eval o (decode o d x) (decode o d y) = decode o d ((expr t).run (val M) u) := by
  let M := model h
  let u : Env M 7 := push x (push y (env M))
  let num (t : Poly) := (expr t).run (val M) u
  let obs (t : Poly) := t.eval o (decode o d x) (decode o d y)
  have mem (t) : M.e (num t) M.nat :=
    (expr_type t).mem (good M) (((fits M).more (a := N) j).more (a := N) i)
  have plus (a b) : Arithmetic.add o (decode o d (num a)) (decode o d (num b)) =
      decode o d (M.app (M.app (op M M.add) (num a)) (num b)) := by
    rw [(plus_spec M).2 _ (mem a) _ (mem b)]
    have k := M.add_ok (mem a) (mem b)
    exact (r.plus _ (mem a) _ (mem b) _ k.1).mp k.2
  have times (a b) : Arithmetic.mul o (decode o d (num a)) (decode o d (num b)) =
      decode o d (M.app (M.app (op M M.mul) (num a)) (num b)) := by
    rw [(times_spec M).2 _ (mem a) _ (mem b)]
    have k := M.mul_ok (mem a) (mem b)
    exact (r.times _ (mem a) _ (mem b) _ k.1).mp k.2
  refine ⟨mem t,?_⟩
  change obs t = decode o d (num t)
  induction t with
  | x | y => rfl
  | zero => exact ((r.empty M.nil M.natural.1.1).mp M.empty).symm
  | succ a ih =>
    change Arithmetic.succ o (obs a) = decode o d (M.app (M.lam M.nat M.succ) (num a))
    rw [ih,M.beta (inc_named M) (mem a)]
    exact (r.step _ (mem a) _ (M.successor (mem a))).mp (M.succ_mem _)
  | twice a ih => exact (congrArg₂ (Arithmetic.add o) ih ih).trans (plus a a)
  | square a ih => exact (congrArg₂ (Arithmetic.mul o) ih ih).trans (times a a)
  | add a b l k => exact (congrArg₂ (Arithmetic.add o) l k).trans (plus a b)
  | mul a b l k => exact (congrArg₂ (Arithmetic.mul o) l k).trans (times a b)

theorem check_iff (h : Witness o z) (r : Link o z d (model h).nat) (a : Identity)
    {x y : Data o z} (i : edge o z x (model h).nat) (j : edge o z y (model h).nat) :
    (check a).Holds (val (model h)) (push x (push y (env (model h)))) ↔
      ¬ a.bad o (decode o d x) (decode o d y) := by
  let M := model h
  let u : Env M 7 := push x (push y (env M))
  have e := evaluate h r i j
  have b : (Tm.eq (expr a.lhs) (expr a.rhs)).Holds (val M) u ↔
      a.lhs.eval o (decode o d x) (decode o d y) = a.rhs.eval o (decode o d x) (decode o d y) := by
    refine (Tm.holds_eq (expr a.lhs) (expr a.rhs) (val M) u).trans ?_
    rw [(e a.lhs).2,(e a.rhs).2]
    exact ⟨congrArg (decode o d),r.inj _ (e a.lhs).1 _ (e a.rhs).1⟩
  unfold check Identity.bad
  split
  · rw [not_not]
    exact b
  exact (holds_neg (.eq (expr_type _) (expr_type _)) (good M)
    (((fits M).more (a := N) j).more (a := N) i)).trans (not_congr b)

theorem counter (h : Witness o z) (r : Link o z d (model h).nat) (l : Arithmetic.Laws o)
    (a : Identity) {y : Data o z} (j : edge o z y (model h).nat) :
    At (model h) ((property a).run (val (model h)) (env (model h))) y ↔
      ¬ a.counter.trueAt (edge o z) (Identity.pair y (model h).nat) := by
  let M := model h
  change TrueAt M (M.app (M.lam M.nat _) y) ↔ _
  rw [M.beta (Tm.named (all N (check a)) (val M) (env M)) j,a.counter_iff r l y j]
  refine (holds_all (check_type a) (good M) ((fits M).more (a := N) j)).trans ?_
  simp only [not_exists,not_and]
  exact forall_congr' fun x => imp_congr_right fun i => check_iff h r a i j

/-- Only the progress obligation is arithmetic-specific. The derived
membership sequent and its proof of progress are both used in the deduction. -/
theorem project (a : Identity) (t : Proves bundle (Work.truth (target ctx (premises a) (goal a))))
    (step : Identity.InternalAt linked a.decreases) : Arithmetic.Projects linked a.query := by
  apply a.project
  apply FirstOrder.derive (Arithmetic.core_in linked) (combine (withLinks (unpack t)) step)
  intro A _ o k
  obtain ⟨_,u⟩ := (FirstOrder.Applying.conclusion_iff _ _).mp k.1
  obtain ⟨basic,z,h,⟨d,w,r⟩,dec⟩ := (Identity.assertion_iff ..).mp k.2
  let M := model h
  have e : M.nat = w := CIC.sameNat h r
  subst w
  have l := ((Arithmetic.basic_iff o).mp basic).2.1
  let P := (property a).run (val M) (env M)
  have m : M.e P (arr M M.nat M.prop) := (property_type a).mem (good M) (fits M)
  have j : (progress @ₜ property a).Holds (val M) (env M) := by
    apply (progressive m).mpr
    intro y i prior
    apply (counter h r l a i).mpr
    intro b
    obtain ⟨x,g,lt,q⟩ := (a.decreases_iff _).mp dec M.nat r.least y i b
    exact (counter h r l a g).mp (prior x g lt) q
  have ass : Assume (premises a) (val M) (env M) :=
    (Assume.add (H := []) (by intro _ e; cases e) j).add (induction_holds M)
  have eq := (holds_eq ..).mp (recover (u z h) (good M) (fits M) ass)
  refine (Identity.assertion_iff ..).mpr ⟨basic,z,h,⟨d,M.nat,r⟩,?_⟩
  intro w i y b
  cases Identity.same_least M.zfc i r.least
  exact (counter h r l a b).mp ((total m).mp eq y b)

theorem addition : Arithmetic.Projects linked sums :=
  project commutes (checked commutes).transfer (sum_from (Arithmetic.fact linked))

theorem irrationality : Arithmetic.Projects linked irrational :=
  project rootTwo (checked rootTwo).transfer (descent_from (Arithmetic.fact linked))

end Numbers

namespace Fusion
open CIC.Maps (Side word record mark)
open Tm
local notation "D" => Ty.var 0
local notation "R" => Ty.var 1
local notation "V" => Tm.var
local infixl:70 " @ₜ " => Tm.app
def endo := Ty.arr D D
def step := Ty.arr D (.arr R R)
def foldType := Ty.arr step (.arr R R)
def ctx := push endo (push endo (push step (push foldType Fin.elim0)))

def act : List Bool → Tm 5
  | [] => V 0
  | a :: w => V (if a then 2 else 1) @ₜ act w

def liftStep (w : List Bool) : Tm 4 := .lam D (V 3 @ₜ act w)

/-- Fold a Church list with the step precomposed once or twice. -/
def source : Side → Tm 4
  | .once w => V 3 @ₜ liftStep w
  | .twice g f => V 3 @ₜ .lam D ((liftStep g).wk @ₜ act f)

def goal (p q : Side) := Tm.eq (source p) (source q)
def left := Side.twice [true] [false]
def right := Side.once [true,false]

theorem act_type (w : List Bool) : Typed (push D ctx) (act w) D := by
  induction w with
  | nil => exact .var 0
  | cons a _ ih =>
    cases a
    · exact .app (.var 1) ih
    exact .app (.var 2) ih

theorem lift_type (w) : Typed ctx (liftStep w) step := .lam (.app (.var 3) (act_type w))

theorem checked : Derives ctx [] (goal left right) := by
  have i : Typed (push D ctx) ((liftStep [true]).wk @ₜ act [false]) (.arr R R) :=
    .app (lift_type _).wk (act_type _)
  have j : Derives (push D ctx) [] (.eq ((liftStep [true]).wk @ₜ act [false])
      (V 3 @ₜ act [true,false])) :=
    .beta (.app (.var 4) (.app (.var 3) (.var 0))) (act_type [false])
  exact .mkComb (.app step (.arr R R)) (.var 3) (.lam i) (.refl (.var 3)) (.abs j)

variable (M : Model)

/-- A finite carrier contains the suffixes needed by both words.
No universe of all list sets is needed. -/
def Supports (a : M.A) (w : List Bool) :=
  ∀ u v, w = u ++ v → M.e (record M v) a

theorem support (p q : List Bool) : ∃ a, Supports M a p ∧ Supports M a q := by
  have bound (l : List (List Bool)) : ∃ a, ∀ w ∈ l, M.e (record M w) a := by
    induction l with
    | nil => exact ⟨M.nil,by simp⟩
    | cons w l ih =>
      obtain ⟨b,h⟩ := ih
      obtain ⟨c,k⟩ := M.zfc.union (M.pair b (M.pair (record M w) (record M w)))
      refine ⟨c,fun u i => (k _).mpr ?_⟩
      rcases List.mem_cons.mp i with rfl | j
      · exact ⟨_,(M.pair_mem ..).mpr (.inr rfl),(M.pair_mem ..).mpr (.inl rfl)⟩
      exact ⟨_,(M.pair_mem ..).mpr (.inl rfl),h u j⟩
  obtain ⟨a,i⟩ := bound (p.tails ++ q.tails)
  exact ⟨a,fun u v e => i _ (List.mem_append_left _ ((List.mem_tails _ _).mpr ⟨u,e.symm⟩)),
    fun u v e => i _ (List.mem_append_right _ ((List.mem_tails _ _).mpr ⟨u,e.symm⟩))⟩

def insert (a : M.A) (b : Bool) (x : M.A) :=
  M.pick fun y => y = M.cons (mark M b) x ∧ M.e y a

theorem insert_named (a : M.A) (b : Bool) : M.ok (Graph (insert M a b)) :=
  ((Exp.equal (.var 0) (.cons (.var 2) (.var 1))).conj (Exp.mem (.var 0) (.var 3))).desc.named
    M (push (mark M b) (push a Fin.elim0))

def prefixFn (a : M.A) (b : Bool) := M.lam a (insert M a b)
def headFn (a : M.A) := M.lam a fun x => M.lam a fun _ => x
def steps (a : M.A) := arr M a (arr M a a)
def sample (a : M.A) := M.lam (steps M a) fun c => M.app c M.nil

def env (a : M.A) := push (prefixFn M a false) (push (prefixFn M a true)
  (push (headFn M a) (push (sample M a) Fin.elim0)))

def val (a : M.A) := standard M (fun _ => a)

theorem head_named (a : M.A) : M.ok (Graph fun x => M.lam a (fun _ => x)) :=
  (Exp.lam (.var 1) (.var 1)).named M (push a Fin.elim0)

theorem sample_named : M.ok (Graph fun c => M.app c M.nil) :=
  (Exp.app (.var 0) .nil).named M Fin.elim0

variable {M} {a : M.A}

theorem fits (i : M.e M.nil a) : Fits ctx (val M a) (env M a) := by
  have j (b) : M.e (prefixFn M a b) (arr M a a) := by
    apply lambda M (insert_named M a b)
    intro x _
    unfold insert
    by_cases h : M.e (M.cons (mark M b) x) a
    · rwa [M.picks (x := M.cons (mark M b) x) (by
        intro y
        exact ⟨And.left,by rintro rfl; exact ⟨rfl,h⟩⟩)]
    rw [CIC.Model.pick,dite_eq_right]
    · exact i
    rintro ⟨y,⟨rfl,k⟩,_⟩
    exact h k
  have k := lambda M (a := a) (head_named M a) fun x l =>
    lambda M (a := a) (f := fun _ => x) (M.sets.point _) (fun _ _ => l)
  have s := lambda M (a := steps M a) (sample_named M) (fun _ h => apply_mem M h i)
  exact Fin.cases (j false) (Fin.cases (j true) (Fin.cases k (Fin.cases s (fun i => i.elim0))))

theorem act_run (w t : List Bool) (h : Supports M a (w ++ t)) :
    (act w).run (val M a) (push (record M t) (env M a)) = record M (w ++ t) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have k : Supports M a (w ++ t) := fun u v e => h (b :: u) v (congrArg (b :: ·) e)
    have u : M.e (record M (w ++ t)) a := k [] _ rfl
    have j : M.e (M.cons (mark M b) (record M (w ++ t))) a := h [] _ rfl
    have e : (act (b :: w)).run (val M a) (push (record M t) (env M a)) =
        M.app (prefixFn M a b) ((act w).run (val M a) (push (record M t) (env M a))) := by
      cases b <;> rfl
    rw [e,ih k,prefixFn,M.beta (insert_named M a b) u]
    apply M.picks
    intro y
    exact ⟨And.left,by rintro rfl; exact ⟨rfl,j⟩⟩

theorem lifted (w t : List Bool) (h : Supports M a (w ++ t)) :
    M.app ((liftStep w).run (val M a) (env M a)) (record M t) =
      M.app (headFn M a) (record M (w ++ t)) := by
  have j : M.e (record M t) a := h w t rfl
  change M.app (M.lam a _) _ = _
  rw [M.beta (Tm.named (V 3 @ₜ act w) (val M a) (env M a)) j]
  exact congrArg (M.app (headFn M a)) (act_run w t h)

theorem observe (s : Side) (h : Supports M a (word s)) :
    M.app ((source s).run (val M a) (env M a)) M.nil = record M (word s) := by
  have i : M.e M.nil a := h _ [] (List.append_nil _).symm
  have g := fits i
  have b : Good (val M a) := fun _ => ⟨_,i⟩
  have e : (source s).run (val M a) (env M a) = M.app (headFn M a) (record M (word s)) := by
    cases s with
    | once w =>
      have j : M.e ((liftStep w).run (val M a) (env M a)) (steps M a) := (lift_type w).mem b g
      change M.app (M.lam (steps M a) _) _ = _
      rw [M.beta (sample_named M) j]
      have m := lifted w [] (M := M) (a := a) (by rw [List.append_nil]; exact h)
      rw [List.append_nil] at m
      exact m
    | twice u w =>
      let t := (liftStep u).wk @ₜ act w
      have k : Typed ctx (.lam D t) step := .lam (.app (lift_type u).wk (act_type w))
      have j : M.e ((Tm.lam D t).run (val M a) (env M a)) (steps M a) := k.mem b g
      change M.app (M.lam (steps M a) _) ((Tm.lam D t).run (val M a) (env M a)) = _
      rw [M.beta (sample_named M) j]
      change M.app (M.lam a _) M.nil = _
      rw [M.beta (t.named (val M a) (env M a)) i]
      have m : Supports M a (w ++ []) := by
        rw [List.append_nil]
        intro l v r
        exact h (u ++ l) v (by rw [word,r,List.append_assoc])
      have l := act_run w [] m
      rw [List.append_nil] at l
      change M.app ((liftStep u).wk.run (val M a) (push M.nil (env M a)))
        ((act w).run (val M a) (push (record M []) (env M a))) = _
      rw [Tm.run_wk,l]
      exact lifted u w h
  have m : M.e (record M (word s)) a := h [] _ rfl
  rw [e,headFn,M.beta (head_named M a) m]
  exact M.beta (f := fun _ => record M (word s)) (M.sets.point _) i

theorem separate {s t : Side} (d : Proves bundle (Work.truth (target ctx [] (goal s t)))) :
    word s = word t := by
  obtain ⟨_,z,h,_,l,r⟩ := (linked_iff _).mp linked_true
  let M := model h
  obtain ⟨a,i,j⟩ := support M (word s) (word t)
  have k : M.e M.nil a := i _ [] (List.append_nil _).symm
  have b : Good (val M a) := fun _ => ⟨_,k⟩
  have e := (Tm.holds_eq ..).mp (recover (interpret d h) b (fits k) (by intro _ m; cases m))
  have eq := (observe s i).symm.trans
    ((congrArg (fun f => M.app f M.nil) e).trans (observe t j))
  apply list_injective (CIC.Maps.distinct h)
  rw [← CIC.Maps.decode h r,← CIC.Maps.decode h r]
  exact congrArg (fun x : FirstOrder.Applying.Data FirstOrder.concrete z =>
    Lists.read FirstOrder.concrete l (DataTerms.value .identity) x.val) eq

theorem project (f g : Term) {s t : Side} (d : Derives ctx [] (goal s t)) :
    Arithmetic.Projects linked (CIC.Maps.query f g s t) := by
  have i := CIC.Maps.normalize f g s
  rw [separate d.transfer] at i
  exact replay (i.trans (CIC.Maps.normalize f g t).symm)

theorem mapMap (f g : Term) : Arithmetic.Projects linked (maps f g) := project f g checked

theorem reversed : ¬ Derives ctx [] (goal left (.once [false,true])) :=
  fun d => (by decide : word left ≠ word (.once [false,true])) (separate d.transfer)

end Fusion

/-- Function extensionality by abstracting a pointwise proof under the fresh binder. -/
theorem Derives.extensional {a b : Ty} {f g : Tm n}
    (i : Typed Γ f (.arr a b)) (j : Typed Γ g (.arr a b))
    (d : Derives (push a Γ) (H.map Tm.wk) (.eq (.app f.wk (.var 0)) (.app g.wk (.var 0)))) :
    Derives Γ H (.eq f g) :=
  (Derives.etaAx i).symm.trans ((Derives.abs d).trans (.etaAx j))

namespace Tests
open Tm
local notation "V" => Tm.var
local notation "B" => Ty.bool
local infixl:70 " @ₜ " => Tm.app

/-- Unary Boolean programs. The diagonal uses Boolean-indexed pairs in the source. -/
inductive Code where
  | always | reflexive | single | ident | cancel

def pairTy := Ty.arr B B
def predTy := Ty.arr pairTy B
def diagonal : Tm 1 := .lam B (V 1)
def first : Tm 1 := .lam pairTy (V 0 @ₜ top)
def body : Code → Tm 1
  | .always => top
  | .reflexive => .eq (V 0) (V 0)
  | .single => .select B @ₜ Examples.singleton B
  | .ident => V 0
  | .cancel => first @ₜ diagonal

def unary (a : Code) : Tm 0 := .lam B (body a)
def higher (a : Code) : Tm 0 := .lam predTy (V 0 @ₜ (unary a).wk)
def flag : Code → Bool
  | .always | .reflexive => true
  | _ => false

def canonical (b : Bool) : Code := if b then .always else .ident

theorem typed (a : Code) : Typed Fin.elim0 (unary a) pairTy := by
  apply Typed.lam
  cases a with
  | always => exact .top
  | ident => exact .var 0
  | reflexive => exact .eq (.var 0) (.var 0)
  | single => exact .app (.select B) (.lam (.eq (.var 0) (.var 1)))
  | cancel => exact .app (.lam (.app (.var 0) .top)) (.lam (.var 1))

theorem bool_checked : Derives Fin.elim0 [] (.eq (unary .always) (unary .reflexive)) :=
  .abs (.deductAntisym (.refl (.var 0)) (.refl (.lam (.var 0))))

theorem choice_checked : Derives Fin.elim0 [] (.eq (unary .single) (unary .ident)) := by
  have d := Examples.selectUnique B
  have e : Examples.unitCtx B = push B (Fin.elim0 : Context 0) := by
    funext i
    exact Fin.cases rfl (fun j => j.elim0) i
  rw [e] at d
  exact .abs d

theorem cancel_checked : Derives Fin.elim0 [] (.eq (unary .cancel) (unary .ident)) := by
  let c := push B (Fin.elim0 : Context 0)
  have i : Typed c diagonal pairTy := .lam (.var 1)
  have j : Typed (push pairTy c) (V 0 @ₜ top) B := .app (.var 0) .top
  have k : Derives c [] (.eq (first @ₜ diagonal) (diagonal @ₜ top)) := .beta j i
  exact .abs (k.trans (.beta (.var 1) Typed.top))

/-- The defining predicate on a Boolean-indexed pair is equality of its two fields. -/
def isDiagonal : Tm 0 := .lam pairTy (.eq (V 0 @ₜ top) (V 0 @ₜ bot))

theorem diagonal_typed : Typed Fin.elim0 isDiagonal (.arr pairTy B) :=
  .lam (.eq (.app (.var 0) .top) (.app (.var 0) .bot))

theorem witness : Derives Fin.elim0 [] (isDiagonal @ₜ unary .always) := by
  have i : Typed (push pairTy Fin.elim0) (.eq (V 0 @ₜ top) (V 0 @ₜ bot)) B :=
    .eq (.app (.var 0) .top) (.app (.var 0) .bot)
  have j : Derives Fin.elim0 [] (.eq (unary .always @ₜ top) top) := .beta Typed.top Typed.top
  have k : Derives Fin.elim0 [] (.eq (unary .always @ₜ bot) top) := .beta Typed.top Typed.bot
  exact .eqMp (Derives.beta i (typed .always)).symm (j.trans k.symm)

def diagonalSet : Tm 0 :=
  .someIn (.arr pairTy pairTy)
    (.eq isDiagonal.wk (.lam pairTy (.eq (V 1 @ₜ V 0) (V 0))))

/-- Instantiate the scoped type definition, then discharge its witness. -/
theorem typedef_checked : Derives Fin.elim0 [] diagonalSet := by
  let σ := fun _ : ℕ => pairTy
  let u : Fin 2 → Tm 0 := Fin.cases isDiagonal (fun _ => unary .always)
  have d := Derives.instType σ Examples.fixedSet_checked (List.Subset.refl _)
  have i (j : Fin 2) : Typed Fin.elim0 (u j) ((Ty.sub σ ∘ Examples.predicateCtx) j) := by
    cases j using Fin.cases
    · exact diagonal_typed
    exact typed .always
  have k : Derives Fin.elim0 [isDiagonal @ₜ unary .always] diagonalSet :=
    .inst u i d (List.Subset.refl _)
  exact .eqMp (.deductAntisym k (witness.weaken (by simp))) witness

theorem normal (a : Code) :
    Derives Fin.elim0 [] (.eq (unary a) (unary (canonical (flag a)))) := by
  cases a with
  | always | ident => exact .refl (typed _)
  | reflexive => exact bool_checked.symm
  | single => exact choice_checked
  | cancel => exact cancel_checked

theorem pointwise {a b : Code} (d : Derives Fin.elim0 [] (.eq (unary a) (unary b))) :
    Derives (push predTy Fin.elim0) [] (.eq (V 0 @ₜ (unary a).wk) (V 0 @ₜ (unary b).wk)) := by
  have u : Derives (push predTy Fin.elim0) [] (.eq (unary a).wk (unary b).wk) := by
    have i := Derives.inst (Δ := push predTy Fin.elim0) (L := []) (fun i => i.elim0)
      (fun i => i.elim0) d (by simp)
    have e (s : Tm 0) : s.inst (m := 1) (fun i => i.elim0) = s.wk := by
      have h {n m : ℕ} (s : Tm n) (r : Fin n → Fin m) : s.inst (Tm.var ∘ r) = s.ren r := by
        induction s generalizing m with
        | lam a s ih =>
          rw [Tm.inst,Tm.ren,← ih]
          have j : Tm.lift (Tm.var ∘ r) = Tm.var ∘ Hstar.Membership.lift r := by
            funext i
            cases i using Fin.cases <;> rfl
          rw [j]
        | _ => simp only [Tm.inst,Tm.ren,Function.comp_apply, *]
      rw [show (fun i : Fin 0 => i.elim0 : Fin 0 → Tm 1) = Tm.var ∘ Fin.succ by
        funext i; exact i.elim0]
      exact h _ _
    rw [Tm.inst,e,e] at i
    exact i
  exact .mkComb (.app pairTy B) (.var 0) (typed a).wk (.refl (.var 0)) u

/-- Two predicates on predicates agree if each agrees at a fresh predicate. -/
theorem setExt {f g : Tm n} (i : Typed Γ f (.arr predTy B)) (j : Typed Γ g (.arr predTy B))
    (d : Derives (push predTy Γ) (H.map Tm.wk) (.eq (f.wk @ₜ V 0) (g.wk @ₜ V 0))) :
    Derives Γ H (.eq f g) := Derives.extensional i j d

theorem evaluateAt (a : Code) :
    Derives (push predTy Fin.elim0) []
      (.eq ((higher a).wk @ₜ V 0) (V 0 @ₜ (unary a).wk)) := by
  have i : Typed (push predTy (push predTy Fin.elim0)) (V 0 @ₜ (unary a).wk.wk) B :=
    .app (.var 0) (typed a).wk.wk
  have d := Derives.beta (H := []) i (.var 0)
  cases a <;> exact d

theorem higher_checked : Derives Fin.elim0 [] (.eq (higher .single) (higher .ident)) :=
  setExt (.lam (.app (.var 0) (typed .single).wk)) (.lam (.app (.var 0) (typed .ident).wk))
    ((evaluateAt .single).trans ((pointwise choice_checked).trans (evaluateAt .ident).symm))

variable {M : Model}

def val (M : Model) := standard M (fun _ => M.prop)
theorem good (M : Model) : Good (val M) := fun _ => ⟨_,M.proof_type True⟩
theorem fits (M : Model) : Fits Fin.elim0 (val M) Fin.elim0 := fun i => i.elim0

theorem closedEq {s t : Tm 0} (d : Derives Fin.elim0 [] (.eq s t)) (M : Model) :
    s.run (val M) Fin.elim0 = t.run (val M) Fin.elim0 :=
  (holds_eq ..).mp (d.valid (good M) (fits M) (by intro _ i; cases i))

def sample (M : Model) (f : M.A) := M.app f (M.proof False)

theorem sample_iff (M : Model) (a : Code) :
    TrueAt M (sample M ((unary a).run (val M) Fin.elim0)) ↔ flag a = true := by
  rw [closedEq (normal a) M]
  unfold sample
  change TrueAt M (M.app (M.lam M.prop _) _) ↔ _
  rw [M.beta ((body (canonical (flag a))).named (val M) Fin.elim0) (M.proof_type _)]
  cases flag a with
  | false => exact (Sets.truth M False).trans (by simp)
  | true => exact iff_of_true (holds_top ..) rfl

def tester (M : Model) := M.lam (arr M M.prop M.prop) (sample M)

theorem sample_named (M : Model) : M.ok (Graph (sample M)) :=
  (Exp.app (.var 0) (.var 1)).named M (push (M.proof False) Fin.elim0)

theorem higher_at (M : Model) (a : Code) :
    M.app ((higher a).run (val M) Fin.elim0) (tester M) =
      sample M ((unary a).run (val M) Fin.elim0) := by
  have k : M.e (tester M) (predTy.denote (val M)) :=
    lambda M (a := arr M M.prop M.prop) (sample_named M)
      (fun _ h => apply_mem M h (M.proof_type False))
  change M.app (M.lam (predTy.denote (val M)) _) _ = _
  rw [M.beta ((V 0 @ₜ (unary a).wk).named (val M) Fin.elim0) k,run,run_wk]
  exact M.beta (sample_named M) ((typed a).mem (good M) (fits M))

inductive Mode where
  | raw | observed | functional

def test (m : Mode) := match m with
  | .functional => higher
  | _ => unary

def equation (m : Mode) (a b : Code) := Tm.eq (test m a) (test m b)

theorem separate {m : Mode} {a b : Code}
    (d : Proves bundle (Work.truth (target Fin.elim0 [] (equation m a b)))) :
    flag a = flag b := by
  obtain ⟨_,z,h,_⟩ := (linked_iff _).mp linked_true
  let M := model h
  have e := (holds_eq ..).mp (recover (interpret d h) (good M) (fits M) (by intro _ k; cases k))
  have r : sample M ((unary a).run (val M) Fin.elim0) =
      sample M ((unary b).run (val M) Fin.elim0) := by
    cases m with
    | raw | observed => exact congrArg (sample M) e
    | functional =>
      rw [← higher_at,← higher_at]
      exact congrArg (fun f => M.app f (tester M)) e
  have j : flag a = true ↔ flag b = true := by rw [← sample_iff M,← sample_iff M,r]
  cases x : flag a <;> cases y : flag b <;> simp_all only [Bool.false_eq_true,iff_false,
    iff_true,not_true_eq_false]

open scoped Algebra
local infixl:70 " ▹ " => Term.app
local notation "K" => Term.k
local notation "I" => Term.identity
local notation "F" => (K ▹ I)

/-- Singleton choice on Booleans tests the predicate at true.
The truth table of equality at x gives the test value x. -/
def pick := pack K F

def code : Code → Term
  | .always => constant
  | .reflexive => branch
  | .single => pick
  | .ident => I
  | .cancel => fst.comp diag

def output : Mode → Code → Term
  | .raw, a => code a
  | .observed, a => table ▹ code a
  | .functional, a => Term.box ▹ (table ▹ code a)

def query (m : Mode) (a b : Code) : Projection.Query := ⟨.result,output m a,output m b⟩

def pickEq : Eqn (table ▹ pick) (table ▹ I) := by
  apply boolExt <;> apply compute <;>
    simp only [pick,pack,Audit.act,Algebra.k_apply,Algebra.pair_apply,Algebra.identity_apply]

def observed (a : Code) : Eqn (table ▹ code a) (table ▹ code (canonical (flag a))) := by
  cases a with
  | always | ident => exact .refl _
  | reflexive => exact boolExample.symm
  | single => exact pickEq
  | cancel => exact cancelExample.arg table

/-- Only the programs with a raw normalization proof may bypass the table. -/
def Safe : Mode → Code → Prop
  | .raw, .reflexive | .raw, .single => False
  | _, _ => True

def normalize (m : Mode) (a : Code) (i : Safe m a) :
    Eqn (output m a) (output m (canonical (flag a))) := by
  cases m with
  | observed => exact observed a
  | functional => exact (observed a).arg .box
  | raw =>
    cases a with
    | always | ident => exact .refl _
    | cancel => exact cancelExample
    | _ => exact False.elim i

theorem project (m : Mode) (a b : Code) (i : Safe m a) (j : Safe m b)
    (d : Derives Fin.elim0 [] (equation m a b)) : Arithmetic.Projects linked (query m a b) := by
  have e := normalize m a i
  rw [separate d.transfer] at e
  exact replay (e.trans (normalize m b j).symm)

def choiceGoal := query .observed .single .ident
def higherGoal := query .functional .single .ident

theorem boolean : Arithmetic.Projects linked boolGoal :=
  project .observed .always .reflexive trivial trivial bool_checked

theorem cancellation : Arithmetic.Projects linked cancelGoal :=
  project .raw .cancel .ident trivial trivial cancel_checked

theorem choice : Arithmetic.Projects linked choiceGoal :=
  project .observed .single .ident trivial trivial choice_checked

theorem higherOrder : Arithmetic.Projects linked higherGoal :=
  project .functional .single .ident trivial trivial higher_checked

theorem negative : ¬ Derives Fin.elim0 [] (equation .functional .always .ident) :=
  fun d => (by decide : flag .always ≠ flag .ident) (separate d.transfer)


open DataTerms (value value_app)
open ScottData (vi vk vc)

def bit (b : Bool) := if b then value K else value F

theorem atBit (M : Model) (a : Code) (b : Bool) :
    TrueAt M (M.app ((unary a).run (val M) Fin.elim0) (M.proof (b = true))) ↔
      flag a = true ∨ b = true := by
  rw [closedEq (normal a) M]
  change TrueAt M (M.app (M.lam M.prop _) _) ↔ _
  rw [M.beta ((body (canonical (flag a))).named (val M) Fin.elim0) (M.proof_type _)]
  cases flag a with
  | false => exact (Sets.truth M _).trans (by simp)
  | true => exact iff_of_true (holds_top ..) (.inl rfl)

theorem computes (a : Code) (b : Bool) :
    app (value (code a)) (bit b) = bit (flag a || b) := by
  have e : value (table ▹ code a) = value (table ▹ code (canonical (flag a))) :=
    (observed a).proves.sound Projection.certified
  rw [value_app,value_app] at e
  have i : TotalBool (bit b) := by cases b <;> first | exact .inr rfl | exact .inl rfl
  rw [(table_iff ..).mp e _ i]
  cases flag a with
  | false => exact vi _
  | true =>
    change app (value (K ▹ K)) _ = value K
    rw [value_app,vk]

open Classical in
def field (M : Model) (f : M.A) (b : Bool) :=
  if TrueAt M (M.app f (M.proof (b = true))) then value K else value F

def TableFor (M : Model) (f : M.A) (x : Completion) :=
  x = pair (field M f true) (field M f false)

theorem coherent (M : Model) (a : Code) :
    TableFor M ((unary a).run (val M) Fin.elim0) (value (output .observed a)) := by
  have h (b : Bool) : app (value (code a)) (bit b) =
      field M ((unary a).run (val M) Fin.elim0) b := by
    rw [computes]
    simp only [field,bit,Bool.or_eq_true,atBit]
  rw [TableFor,output,value_app,table_at]
  exact congrArg₂ pair (h true) (h false)

/-- Higher-order evaluation is exact at every predicate respecting the tables. -/
theorem functional (a : Code) (P : M.A) (p : Completion)
    (i : M.e P (predTy.denote (val M)))
    (k : ∀ f, M.e f (pairTy.denote (val M)) → ∀ x, TableFor M f x →
      (TrueAt M (M.app P f) ↔ app p x = value K)) :
    TrueAt M (M.app ((higher a).run (val M) Fin.elim0) P) ↔
      app (value (output .functional a)) p = value K := by
  change TrueAt M (M.app (M.lam (predTy.denote (val M)) _) _) ↔ _
  rw [M.beta ((V 0 @ₜ (unary a).wk).named (val M) Fin.elim0) i,run,run_wk]
  rw [output,value_app,Term.box,value_app,vc,vi]
  exact k _ ((typed a).mem (good M) (fits M)) _ (coherent M a)


def represented (M : Model) (f : M.A) := pair (field M f true) (field M f false)

theorem diagonal_iff {f : M.A} (k : M.e f (pairTy.denote (val M))) :
    TrueAt M (M.app (isDiagonal.run (val M) Fin.elim0) f) ↔
      app (comp (value diag) (value fst)) (represented M f) = represented M f := by
  have i : top.run (val M) (Fin.elim0 : Env M 0) = M.proof (true = true) :=
    (bool_eq M (Typed.top.mem (good M) (fits M)) (M.proof_type _)).mpr
      (iff_of_true (holds_top ..) ((Sets.truth ..).mpr rfl))
  have j : bot.run (val M) (Fin.elim0 : Env M 0) = M.proof (false = true) :=
    (bool_eq M (Typed.bot.mem (good M) (fits M)) (M.proof_type _)).mpr
      (iff_of_false (not_bot (val M) Fin.elim0) (fun h => Bool.false_ne_true ((Sets.truth ..).mp h)))
  change TrueAt M (M.app (M.lam (pairTy.denote (val M)) _) _) ↔ _
  rw [M.beta (Tm.named (.eq (V 0 @ₜ top) (V 0 @ₜ bot)) (val M) Fin.elim0) k]
  change TrueAt M (M.proof (M.app f (top.run (val M) (Fin.elim0 : Env M 0)) =
    M.app f (bot.run (val M) (Fin.elim0 : Env M 0)))) ↔ _
  have u (b : Bool) := apply_mem M (a := M.prop) (b := M.prop) k (M.proof_type (b = true))
  rw [Sets.truth,i,j,bool_eq M (u true) (u false),represented,diagonal_fixed]
  unfold field
  split <;> split <;> simp_all only [projections_ne,Ne.symm projections_ne,
    iff_true,iff_false,not_true_eq_false]

/-- A scoped type definition supplies a fixed-point set. Its endomorphism
can differ off that set from the particular computable projection. -/
theorem typedef_range {z : Completion} (h : FirstOrder.Applying.Witness FirstOrder.concrete z) :
    let M := model h
    ∃ r, M.e r (arr M (arr M M.prop M.prop) (arr M M.prop M.prop)) ∧
      ∀ f, M.e f (arr M M.prop M.prop) →
        (M.app r f = f ↔ app (comp (value diag) (value fst)) (represented M f) = represented M f) := by
  let M := model h
  let a := Ty.arr pairTy pairTy
  let t : Tm 1 := .eq isDiagonal.wk (.lam pairTy (.eq (V 1 @ₜ V 0) (V 0)))
  have i : Typed (push a Fin.elim0) t B :=
    .eq diagonal_typed.wk (.lam (.eq (.app (.var 1) (.var 0)) (.var 0)))
  have d := recover (interpret typedef_checked.transfer h) (good M) (fits M) (by intro _ e; cases e)
  obtain ⟨r,j,u⟩ := (holds_some i (good M) (fits M)).mp d
  refine ⟨r,j,fun f k => ?_⟩
  have e := congrArg (fun g => M.app g f) ((holds_eq ..).mp u)
  rw [Tm.run_wk,Tm.run,M.beta (Tm.named (.eq (V 1 @ₜ V 0) (V 0)) (val M)
    (push r Fin.elim0)) (show M.e f (pairTy.denote (val M)) from k)] at e
  rw [← diagonal_iff (M := M) k,e]
  exact (Sets.truth ..).symm

end Tests

/-- The supported translations fix the target from the source syntax
and program parameters. The arithmetic case also needs a descent proof. -/
inductive Compiles : {n : ℕ} → Context n → List (Tm n) → Tm n → Projection.Query → Prop where
  | arithmetic (a : Identity) (step : Identity.InternalAt linked a.decreases) :
      Compiles Numbers.ctx (Numbers.premises a) (Numbers.goal a) a.query
  | fusion (s t : CIC.Maps.Side) (f g : Term) :
      Compiles Fusion.ctx [] (Fusion.goal s t) (CIC.Maps.query f g s t)
  | test (m : Tests.Mode) (a b : Tests.Code) (i : Tests.Safe m a) (j : Tests.Safe m b) :
      Compiles Fin.elim0 [] (Tests.equation m a b) (Tests.query m a b)

theorem Derives.project {q : Projection.Query} (d : Derives Γ H p) (c : Compiles Γ H p q) :
    Arithmetic.Projects linked q := by
  cases c with
  | arithmetic a step => exact Numbers.project a d.transfer step
  | fusion _ _ f g => exact Fusion.project f g d
  | test m a b i j => exact Tests.project m a b i j d

/-- Both the short formula and its guarded native equation are Horn conclusions. -/
theorem Derives.exportShort {q : Projection.Query} (d : Derives Γ H p) (c : Compiles Γ H p q) :
    Proves bundle (Work.truth (target Γ H p)) ∧ Arithmetic.Projects linked q :=
  ⟨d.transfer,d.project c⟩

namespace Presentation

/-- Both parts of a computational answer in the five-tag theory. -/
def Answer (q : Projection.Query) :=
  Proves ConcreteHOL (Work.truth q.project) ∧
    Proves ConcreteHOL (.eq (q.inputs.close q.lhs) (q.inputs.close q.rhs))

theorem answer {q : Projection.Query} (h : Eqn (q.inputs.close q.lhs) (q.inputs.close q.rhs)) :
    Answer q :=
  ⟨simulation (Signed.lift (local_in base) h.valid.proves),
    simulation (Signed.lift (local_in base) h.proves)⟩

/-- These six computational proofs are independent of the numeral link.
The seventh example, descent for the square root of two, uses that link. -/
theorem localAnswers (f g : Term) :
    Answer boolGoal ∧ Answer cancelGoal ∧ Answer sums ∧ Answer (maps f g) ∧
      Answer Tests.choiceGoal ∧ Answer Tests.higherGoal :=
  ⟨answer boolExample,answer cancelExample,answer addComm,answer (mapComp f g),
    answer Tests.pickEq,answer (Tests.pickEq.arg .box)⟩

end Presentation

end Hstar.Observation.Completion.HOL
