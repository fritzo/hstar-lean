module

public import Hstar.Projection.Syntax

/-! # A bounded calculus with explicit substitution

The term indices are compiled expressions. Typing and definitional
equality are separate inductive judgments. A proposition has a unique
possible proof, so its introduction rules can erase proof terms.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Projection.CIC
open Hstar.Membership Hstar.Membership.Relations Hstar.Membership.Hierarchy
variable {n : ℕ}

inductive Ctx : ℕ → Type 1 where
  | root : Ctx 9
  | ext {n : ℕ} (g : Ctx n) (a : Exp n) : Ctx (n + 1)

namespace Ctx

def level : {n : ℕ} → Ctx n → Fin 8 → Exp n
  | _, .root, i => .var i.succ
  | _, .ext g _, i => (g.level i).wk

def selector : {n : ℕ} → Ctx n → Exp n
  | _, .root => .var 0
  | _, .ext g _ => g.selector.wk

structure Frame (g : Ctx n) (M : Model) (v : Env M n) : Prop where
  small : ∀ i, Cover M.e M.ok ((g.level i).run M v)
  higher : ∀ i j, i < j → M.e ((g.level i).run M v) ((g.level j).run M v)
  choose : ∀ i, M.Chooses ((g.level i).run M v) (g.selector.run M v)

def Good : {n : ℕ} → Ctx n → (M : Model) → Env M n → Prop
  | _, .root, M, v => Frame .root M v
  | _, .ext g a, M, v => g.Good M (v ∘ Fin.succ) ∧ M.e (v 0) (a.run M (v ∘ Fin.succ))

theorem frame {g : Ctx n} {M : Model} {v : Env M n} (h : g.Good M v) : g.Frame M v := by
  induction g with
  | root => exact h
  | ext g a ih =>
    have j := ih h.1
    exact ⟨j.small,j.higher,j.choose⟩

theorem extend {g : Ctx n} {M : Model} {v : Env M n} (h : g.Good M v) {a : Exp n} {x}
    (i : M.e x (a.run M v)) : (g.ext a).Good M (push x v) := ⟨h,i⟩

end Ctx

namespace Model
variable (M : Model)

theorem unpack {f a : M.A} {b : M.A → M.A} (h : M.e f (M.pi a b)) : M.Section a b f := by
  unfold pi set pick at h
  split at h
  · rename_i i
    exact (i.exists.choose_spec f).mp h
  exact (M.empty f h).elim

theorem form {k : Kind} {d u} (c : Cover M.e M.ok u) (i : M.e d u) :
    M.e (M.data k d) u ∧ M.Least k d (M.data k d) := by
  cases k with
  | list => exact M.list_small c i
  | nat =>
    obtain ⟨w,j⟩ := M.zfc.infinity
    have h := M.least ((M.nat_iff d w).mpr j)
    exact ⟨c.down M.sets (M.nat_small c) (h.2 _ ((M.nat_iff ..).mpr M.numbers.1)),h⟩

end Model

namespace Exp
def arr (a b : Exp n) := pi a b.wk
def rel (d : Exp n) := arr d (arr d prop)
def nat : Exp n := data .nat nil
def list (a : Exp n) := data .list a

/-- The result of the recursive call is the newest argument of a step. -/
def branch (k : Kind) (d : Exp n) (p : Exp (n + 1)) : Exp n :=
  match k with
  | .nat => pi (data .nat d) (pi p (p.under.inst (succ (.var 0))).wk)
  | .list => pi d (pi (list d.wk) (pi p.under
      (p.under.under.inst (cons (.var 1) (.var 0))).wk))

end Exp

inductive Judgment (n : ℕ) where
  | has (t a : Exp n)
  | conv (t u : Exp n)

def proves (p : Exp n) := Judgment.has .nil p

def Judgment.read (j : Judgment n) : Test n :=
  match j with
  | .has t a => Exp.mem t a
  | .conv t u => Exp.equal t u

local infixl:70 " ⋆ " => Exp.app
local notation "V" => Exp.var

inductive Derives : {n : ℕ} → Ctx n → Judgment n → Prop where
  | univ {n : ℕ} {g : Ctx n} (i j : Fin 8) : i < j → Derives g (.has (g.level i) (g.level j))
  | cumulative {n : ℕ} {g : Ctx n} {t i j : _} : Derives g (.has t (g.level i)) → i < j →
      Derives g (.has t (g.level j))
  | var {n : ℕ} {g : Ctx n} {a : _} : Derives (g.ext a) (.has (V 0) a.wk)
  | weaken {n : ℕ} {g : Ctx n} {t a b : _} : Derives g (.has t a) → Derives (g.ext b) (.has t.wk a.wk)
  | subst {n : ℕ} {g : Ctx n} {a b t x : _} : Derives (g.ext a) (.has t b) → Derives g (.has x a) →
      Derives g (.has (t.inst x) (b.inst x))
  | convert {n : ℕ} {g : Ctx n} {t a b : _} : Derives g (.has t a) → Derives g (.conv a b) →
      Derives g (.has t b)
  | reduce {n : ℕ} {g : Ctx n} {t u a : _} : Derives g (.has t a) → Derives g (.conv t u) →
      Derives g (.has u a)
  | raw {n : ℕ} {g : Ctx n} (t : Raw n) : Derives g (.conv t.emit (t.expand V))
  | plug {n : ℕ} {g : Ctx n} (t : Raw (n + 1)) (x : Exp n) :
      Derives g (.conv (t.emit.inst x) (t.expand (Fin.cases x V)))
  | refl {n : ℕ} {g : Ctx n} (t) : Derives g (.conv t t)
  | symm {n : ℕ} {g : Ctx n} {t u : _} : Derives g (.conv t u) → Derives g (.conv u t)
  | trans {n : ℕ} {g : Ctx n} {t u w : _} : Derives g (.conv t u) → Derives g (.conv u w) →
      Derives g (.conv t w)
  | congr {n : ℕ} {g : Ctx n} {f h x y : _} : Derives g (.conv f h) → Derives g (.conv x y) →
      Derives g (.conv (f ⋆ x) (h ⋆ y))
  | inst {n : ℕ} {g : Ctx n} {x y : _} (p : Exp (n + 1)) : Derives g (.conv x y) →
      Derives g (.conv (p.inst x) (p.inst y))
  | pi {n : ℕ} {g : Ctx n} {a b i : _} : Derives g (.has a (g.level i)) →
      Derives (g.ext a) (.has b ((g.ext a).level i)) → Derives g (.has (.pi a b) (g.level i))
  | lam {n : ℕ} {g : Ctx n} {a b i t : _} : Derives g (.has a (g.level i)) →
      Derives (g.ext a) (.has b ((g.ext a).level i)) → Derives (g.ext a) (.has t b) →
      Derives g (.has (.lam a t) (.pi a b))
  | app {n : ℕ} {g : Ctx n} {a b f x : _} : Derives g (.has f (.pi a b)) → Derives g (.has x a) →
      Derives g (.has (f ⋆ x) (b.inst x))
  | beta {n : ℕ} {g : Ctx n} {a b t x : _} : Derives (g.ext a) (.has t b) → Derives g (.has x a) →
      Derives g (.conv ((Exp.lam a t) ⋆ x) (t.inst x))
  | eta {n : ℕ} {g : Ctx n} {a b f : _} : Derives g (.has f (.pi a b)) →
      Derives g (.conv f (.lam a (f.wk ⋆ V 0)))
  | prop {n : ℕ} {g : Ctx n} (i) : Derives g (.has .prop (g.level i))
  | proofType {n : ℕ} {g : Ctx n} {p : _} (i) : Derives g (.has p .prop) → Derives g (.has p (g.level i))
  | irr {n : ℕ} {g : Ctx n} {p t u : _} : Derives g (.has p .prop) → Derives g (.has t p) →
      Derives g (.has u p) → Derives g (.conv t u)
  | all {n : ℕ} {g : Ctx n} {a i p : _} : Derives g (.has a (g.level i)) →
      Derives (g.ext a) (.has p .prop) → Derives g (.has (.all a p) .prop)
  | intro {n : ℕ} {g : Ctx n} {a p : _} : Derives (g.ext a) (proves p) → Derives g (proves (.all a p))
  | elim {n : ℕ} {g : Ctx n} {a p x : _} : Derives g (proves (.all a p)) → Derives g (.has x a) →
      Derives g (proves (p.inst x))
  | equal {n : ℕ} {g : Ctx n} {a t u : _} : Derives g (.has t a) → Derives g (.has u a) →
      Derives g (.has (.eq t u) .prop)
  | eqIntro {n : ℕ} {g : Ctx n} {a t u : _} : Derives g (.has t a) → Derives g (.conv t u) →
      Derives g (proves (.eq t u))
  | eqRec {n : ℕ} {g : Ctx n} {t u z : _} (p : Exp (n + 1)) : Derives g (proves (.eq t u)) →
      Derives g (.has z (p.inst t)) → Derives g (.has z (p.inst u))
  | propext {n : ℕ} {g : Ctx n} {p q : _} : Derives g (.has p .prop) → Derives g (.has q .prop) →
      Derives (g.ext p) (proves q.wk) → Derives (g.ext q) (proves p.wk) →
      Derives g (proves (.eq p q))
  | existsIntro {n : ℕ} {g : Ctx n} {x a : _} : Derives g (.has x a) → Derives g (proves (.nonempty a))
  | choice {n : ℕ} {g : Ctx n} {a i : _} : Derives g (.has a (g.level i)) → Derives g (proves (.nonempty a)) →
      Derives g (.has (g.selector ⋆ a) a)
  | nat {n : ℕ} {g : Ctx n} (i) : Derives g (.has .nat (g.level i))
  | natLabel {n : ℕ} {g : Ctx n} (d) : Derives g (.has .nil (.labels .nat d))
  | zero {n : ℕ} {g : Ctx n} : Derives g (.has .nil .nat)
  | succ {n : ℕ} {g : Ctx n} {x : _} : Derives g (.has x .nat) → Derives g (.has (.succ x) .nat)
  | list {n : ℕ} {g : Ctx n} {a i : _} : Derives g (.has a (g.level i)) → Derives g (.has (.list a) (g.level i))
  | nil {n : ℕ} {g : Ctx n} {a i : _} : Derives g (.has a (g.level i)) → Derives g (.has .nil (.list a))
  | cons {n : ℕ} {g : Ctx n} {a i x t : _} : Derives g (.has a (g.level i)) → Derives g (.has x a) →
      Derives g (.has t (.list a)) → Derives g (.has (.cons x t) (.list a))
  | recursor {n : ℕ} {g : Ctx n} {k d i j p z s x : _} : Derives g (.has d (g.level i)) →
      Derives (g.ext (.data k d)) (.has p ((g.ext (.data k d)).level j)) →
      Derives g (.has z (p.inst .nil)) → Derives g (.has s (.branch k d p)) →
      Derives g (.has x (.data k d)) → Derives g (.has (.recur k d z s x) (p.inst x))
  | iotaNil {n : ℕ} {g : Ctx n} (k d z s) : Derives g (.conv (.recur k d z s .nil) z)
  | iotaNode {n : ℕ} {g : Ctx n} {k d i a x : _} (z s) : Derives g (.has d (g.level i)) →
      Derives g (.has a (.labels k d)) → Derives g (.has x (.data k d)) →
      Derives g (.conv (.recur k d z s (.node k a x)) (.step k s a x (.recur k d z s x)))
  | instVar {n : ℕ} {g : Ctx n} (t) : Derives g (.conv ((V 0).inst t) t)
  | cancel {n : ℕ} {g : Ctx n} (a x : Exp n) : Derives g (.conv (a.wk.inst x) a)
  | lamCongr {n : ℕ} {g : Ctx n} {a t u : _} : Derives (g.ext a) (.conv t u) →
      Derives g (.conv (.lam a t) (.lam a u))
  | piCongr {n : ℕ} {g : Ctx n} {a t u : _} : Derives (g.ext a) (.conv t u) →
      Derives g (.conv (.pi a t) (.pi a u))
  | empty {n : ℕ} {g : Ctx n} (i) : Derives g (.has .nil (g.level i))
  | nonempty {n : ℕ} {g : Ctx n} {a i : _} : Derives g (.has a (g.level i)) →
      Derives g (.has (.nonempty a) .prop)
  | hyp {n : ℕ} {g : Ctx n} {p : _} : Derives g (.has p .prop) → Derives (g.ext p) (proves p.wk)
  | falseType {n : ℕ} {g : Ctx n} : Derives g (.has .nil .prop)
  | absurd {n : ℕ} {g : Ctx n} {p : _} : Derives g (.has p .prop) → Derives g (proves .nil) →
      Derives g (proves p)
  | eqArg {n : ℕ} {g : Ctx n} {x y : _} (t : Raw (n + 1)) :
      Derives g (proves (.eq x y)) →
      Derives g (proves (.eq (t.expand (Fin.cases x V)) (t.expand (Fin.cases y V))))
  | eqSymm {n : ℕ} {g : Ctx n} {x y : _} : Derives g (proves (.eq x y)) →
      Derives g (proves (.eq y x))
  | eqTrans {n : ℕ} {g : Ctx n} {x y z : _} : Derives g (proves (.eq x y)) →
      Derives g (proves (.eq y z)) → Derives g (proves (.eq x z))
  | induction {n : ℕ} {g : Ctx n} {k d i x : _} (p : Exp (n + 1)) :
      Derives g (.has d (g.level i)) → Derives g (.has x (.data k d)) →
      Derives (g.ext (.data k d)) (.has p .prop) → Derives g (proves (p.inst .nil)) →
      Derives (((g.ext (.labels k d)).ext (Exp.data k d).wk).ext p.under)
        (proves (p.under.under.under.inst (.node k (.var 2) (.var 1)))) →
      Derives g (proves (p.inst x))
  | respects {n : ℕ} {g : Ctx n} {d r f : _} :
      Derives ((g.ext d).ext d.wk) (proves (.all (r.wk.wk ⋆ V 1 ⋆ V 0)
        (.eq (f.wk.wk.wk ⋆ V 2) (f.wk.wk.wk ⋆ V 1)))) →
      Derives g (proves (.proof (Exp.respects d r f)))
  | quot {n : ℕ} {g : Ctx n} {d r i : _} : Derives g (.has d (g.level i)) → Derives g (.has r (.rel d)) →
      Derives g (.has (.quot d r) (g.level i))
  | mk {n : ℕ} {g : Ctx n} {d r x : _} : Derives g (.has r (.rel d)) → Derives g (.has x d) →
      Derives g (.has (.classOf d r x) (.quot d r))
  | sound {n : ℕ} {g : Ctx n} {d r x y : _} : Derives g (.has x d) → Derives g (.has y d) →
      Derives g (proves (r ⋆ x ⋆ y)) → Derives g (proves (.eq (.classOf d r x) (.classOf d r y)))
  | lift {n : ℕ} {g : Ctx n} {d r f b i q : _} : Derives g (.has d (g.level i)) →
      Derives g (.has f (.arr d b)) → Derives g (proves (.proof (Exp.respects d r f))) →
      Derives g (.has q (.quot d r)) → Derives g (.has (.lift g.selector f q) b)
  | liftMk {n : ℕ} {g : Ctx n} {d r f i x : _} : Derives g (.has d (g.level i)) → Derives g (.has x d) →
      Derives g (proves (.proof (Exp.respects d r f))) →
      Derives g (.conv (.lift g.selector f (.classOf d r x)) (f ⋆ x))


def Judgment.Holds (j : Judgment n) (M : Model) (v : Env M n) : Prop :=
  match j with
  | .has t a => M.e (t.run M v) (a.run M v)
  | .conv t u => t.run M v = u.run M v

theorem Judgment.meaning (j : Judgment n) (M : Model) (v : Env M n) :
    j.read.run M v ↔ j.Holds M v := by cases j <;> rfl

theorem branch_at (M : Model) (v : Env M n) (k : Kind) (d s : Exp n) (p : Exp (n + 1))
    (h : M.e (s.run M v) ((Exp.branch k d p).run M v)) :
    ∀ a, M.e a (M.labels k (d.run M v)) →
    ∀ x, M.e x (M.data k (d.run M v)) → ∀ y, M.e y (p.run M (push x v)) →
      M.e (M.step k (s.run M v) a x y) (p.run M (push (M.node k a x) v)) := by
  intro a ha x hx y hy
  cases k with
  | nat =>
    have j := (M.unpack ((M.unpack h).2 x hx)).2 y hy
    change M.e _ (p.under.run M (push (M.succ x) (push x v))) at j
    rwa [Exp.under_run] at j
  | list =>
    have w := M.unpack ((M.unpack ((M.unpack h).2 a ha)).2 x hx)
    have j := w.2 y (show M.e y (p.under.run M (push x (push a v))) by
      rwa [Exp.under_run])
    change M.e _ (p.under.under.run M (push (M.cons a x) (push x (push a v)))) at j
    rwa [Exp.under_run,Exp.under_run] at j

theorem Model.true_iff (M : Model) (p : Prop) : M.e M.nil (M.proof p) ↔ p :=
  (M.proof_mem ..).trans (and_iff_right rfl)

theorem valid {g : Ctx n} {j : Judgment n} (d : Derives g j) (M : Model) (v : Env M n)
    (h : g.Good M v) : j.Holds M v := by
  induction d with
  | univ i j k => exact (Ctx.frame h).higher _ _ k
  | cumulative _ k ih =>
    exact ((Ctx.frame h).small _).trans _ ((Ctx.frame h).higher _ _ k) _ (ih _ h)
  | var => exact h.2
  | weaken _ ih => exact ih _ h.1
  | subst _ _ ih jh => exact ih _ (Ctx.extend h (jh v h))
  | convert _ _ ih jh => exact Eq.mp (congrArg (M.e _) (jh v h)) (ih v h)
  | reduce _ _ ih jh => exact Eq.mp (congrArg (fun x => M.e x _) (jh v h)) (ih v h)
  | raw t => exact t.correct V M v v (fun _ => rfl)
  | plug t x => exact t.plug M v x
  | refl => rfl
  | symm _ ih => exact Eq.symm (ih v h)
  | trans _ _ ih jh => exact Eq.trans (ih v h) (jh v h)
  | congr _ _ ih jh => exact congrArg₂ M.app (ih v h) (jh v h)
  | inst p _ ih => exact congrArg (fun x => p.run M (push x v)) (ih v h)
  | @pi _ g a b i _ _ ih jh =>
    exact (Exp.pi_mem (a := a) (b := b) (v := v) ((Ctx.frame h).small i) (ih v h)
      (fun _ t => jh _ (Ctx.extend h t))).1
  | @lam _ g a b i t _ _ _ ih jh kh =>
    apply ((Exp.pi_mem (a := a) (b := b) (v := v) ((Ctx.frame h).small i) (ih v h)
      (fun _ u => jh _ (Ctx.extend h u))).2 _).mpr
    refine ⟨M.eta (t.named M v),fun x l => ?_⟩
    change M.e (M.app (M.lam _ _) x) _
    rw [M.beta (t.named M v) l]
    exact kh _ (Ctx.extend h l)
  | app _ _ ih jh => exact (M.unpack (ih v h)).2 _ (jh v h)
  | @beta _ _ _ _ t _ _ _ _ jh => exact M.beta (t.named M v) (jh v h)
  | eta _ ih => exact (M.unpack (ih v h)).1
  | prop i => exact M.prop_small ((Ctx.frame h).small i)
  | proofType i _ ih =>
    exact ((Ctx.frame h).small i).trans _ (M.prop_small ((Ctx.frame h).small i)) _ (ih v h)
  | irr _ _ _ ih jh kh =>
    have k := (M.prop_mem _).mp (ih v h)
    exact (k _ (jh v h)).trans (k _ (kh v h)).symm
  | all => exact M.proof_type _
  | intro _ ih => exact (M.true_iff _).mpr (fun _ l => ih _ (Ctx.extend h l))
  | elim _ _ ih jh => exact ((M.true_iff _).mp (ih v h)) _ (jh v h)
  | equal => exact M.proof_type _
  | eqIntro _ _ _ jh => exact (M.true_iff _).mpr (jh v h)
  | eqRec p _ _ ih jh =>
    exact Eq.mp (congrArg (fun x => M.e _ (p.run M (push x v))) ((M.true_iff _).mp (ih v h))) (jh v h)
  | propext _ _ _ _ ih jh kh lh =>
    apply (M.true_iff _).mpr
    apply M.zfc.ext
    intro x
    exact ⟨fun l => ((M.prop_mem _).mp (ih v h) _ l).symm ▸ kh _ (Ctx.extend h l),
      fun l => ((M.prop_mem _).mp (jh v h) _ l).symm ▸ lh _ (Ctx.extend h l)⟩
  | existsIntro _ ih => exact (M.true_iff _).mpr ⟨_,ih v h⟩
  | choice _ _ ih jh => exact (Ctx.frame h).choose _ _ (ih v h) ((M.true_iff _).mp (jh v h))
  | nat i => exact M.nat_small ((Ctx.frame h).small i)
  | natLabel => exact (M.pair_mem _ _ _).mpr (.inl rfl)
  | zero => exact M.natural.1.1
  | succ _ ih =>
    exact M.natural.1.2 _ ((M.pair_mem _ _ _).mpr (.inl rfl)) _ (ih v h)
  | list _ ih => exact (M.list_small ((Ctx.frame h).small _) (ih v h)).1
  | nil _ ih => exact (M.list_small ((Ctx.frame h).small _) (ih v h)).2.1.1
  | cons _ _ _ ih jh kh =>
    exact (M.list_small ((Ctx.frame h).small _) (ih v h)).2.1.2 _ (jh v h) _ (kh v h)
  | @recursor _ _ k d i _ p _ s _ _ _ _ _ _ ih _ kh lh mh =>
    exact M.recursor (M.form (k := k) ((Ctx.frame h).small i) (ih v h)).2 (p.named M v)
      (kh v h) (branch_at M v k d s p (lh v h)) _ (mh v h)
  | iotaNil => exact M.iota_nil ..
  | @iotaNode _ _ k _ i _ _ _ _ _ _ _ ih jh kh =>
    cases k <;> exact M.iota_node (M.form ((Ctx.frame h).small i) (ih v h)).2 _ _ (jh v h) (kh v h)
  | instVar | cancel => rfl
  | @lamCongr _ _ a t u _ ih =>
    apply M.zfc.ext
    intro z
    change M.e z (M.lam (a.run M v) (fun x => t.run M (push x v))) ↔
      M.e z (M.lam (a.run M v) (fun x => u.run M (push x v)))
    rw [M.lam_mem _ (t.named M v),M.lam_mem _ (u.named M v)]
    exact exists_congr fun x => and_congr_right fun i => by
      rw [show t.run M (push x v) = u.run M (push x v) from ih _ (Ctx.extend h i)]
  | @piCongr _ _ a t u _ ih =>
    apply congrArg M.set
    funext f
    apply propext
    refine and_congr Iff.rfl (forall_congr' fun x => imp_congr_right fun i => ?_)
    exact iff_of_eq (congrArg (M.e _) (ih _ (Ctx.extend h i)))
  | empty i => exact M.nil_small ((Ctx.frame h).small i)
  | nonempty => exact M.proof_type _
  | hyp _ ih => exact Eq.mp (congrArg (fun y => M.e y _) ((M.prop_mem _).mp (ih _ h.1) _ h.2)) h.2
  | falseType => exact (M.prop_mem _).mpr (fun x i => (M.empty x i).elim)
  | absurd _ _ _ jh => exact (M.empty _ (jh v h)).elim
  | @eqArg _ _ x y t _ ih =>
    have e : x.run M v = y.run M v := (M.true_iff _).mp (ih v h)
    exact (M.true_iff _).mpr ((t.plug M v x).symm.trans
      ((congrArg (fun a => t.emit.run M (push a v)) e).trans (t.plug M v y)))
  | eqSymm _ ih => exact (M.true_iff _).mpr (Eq.symm ((M.true_iff _).mp (ih v h)))
  | eqTrans _ _ ih jh =>
    exact (M.true_iff _).mpr (Eq.trans ((M.true_iff _).mp (ih v h)) ((M.true_iff _).mp (jh v h)))
  | @induction _ g k d i x p _ _ _ _ _ id ix _ iz ihs =>
    have l := (M.form (k := k) ((Ctx.frame h).small i) (id v h)).2
    have named := (Exp.mem .nil p).named M v
    refine M.induction l (p := fun y => M.e M.nil (p.run M (push y v))) named
      (iz v h) ?_ _ (ix v h)
    intro a ia y iy j
    have f := Ctx.extend (a := .labels k d) (x := a) h (by cases k <;> exact ia)
    have b := Ctx.extend (a := (Exp.data k d).wk) f iy
    have q := ihs _ (Ctx.extend (a := p.under) b
      (show M.e M.nil (p.under.run M (push y (push a v))) from by rwa [Exp.under_run]))
    change M.e M.nil (p.under.under.under.run M
      (push ((Exp.node k (V 2) (V 1)).run M (push M.nil (push y (push a v))))
        (push M.nil (push y (push a v))))) at q
    rw [Exp.under_run,Exp.under_run,Exp.under_run] at q
    cases k <;> exact q
  | @respects _ _ d r f _ ih =>
    apply (M.true_iff _).mpr
    intro x i y j t
    have b := Ctx.extend (a := d.wk) (Ctx.extend (a := d) h i) j
    exact (M.true_iff _).mp (((M.true_iff _).mp (ih _ b)) M.nil t)
  | quot _ _ ih _ => exact M.quot_small ((Ctx.frame h).small _) (ih v h) _
  | mk _ _ _ jh => exact (M.quot_mem ..).mpr ⟨_,jh v h,rfl⟩
  | sound _ _ _ ih jh kh => exact (M.true_iff _).mpr (M.sound (ih v h) (jh v h) (kh v h))
  | @lift _ g d r f b i q _ _ _ _ ih jh kh lh =>
    obtain ⟨x,l,t⟩ := (M.quot_mem ..).mp (lh v h)
    change M.e (M.app _ (M.app _ (q.run M v))) _
    rw [← t,M.lift_mk (f := f.run M v) (r := r.run M v) ((Ctx.frame h).small i) (ih v h) ((Ctx.frame h).choose i)
      l ((M.true_iff _).mp (kh v h))]
    exact (M.unpack (jh v h)).2 _ l
  | @liftMk _ _ _ _ _ i _ _ _ _ ih jh kh =>
    exact M.lift_mk ((Ctx.frame h).small i) (ih v h) ((Ctx.frame h).choose i)
      (jh v h) ((M.true_iff _).mp (kh v h))


/-- A source context starts at the fixed frame. Each binder type must have
a universe. Propositions can use the proof-type rule. -/
inductive Formed : {n : ℕ} → Ctx n → Prop where
  | root : Formed .root
  | ext {n : ℕ} {g : Ctx n} (a : Raw n) {i : Fin 8} :
      Formed g → Derives g (.has a.emit (g.level i)) → Formed (g.ext a.emit)

namespace Raw

def Typed (g : Ctx n) (t a : Raw n) :=
  Formed g ∧ Derives g (.has t.emit a.emit)

def Convertible (g : Ctx n) (t u a : Raw n) :=
  Typed g t a ∧ Derives g (.conv t.emit u.emit)

def Proved (g : Ctx n) (p : Raw n) :=
  Typed g p .prop ∧ Derives g (proves p.emit)

theorem converted {g : Ctx n} {t u a : Raw n} (d : Convertible g t u a) :
    Typed g u a := ⟨d.1.1,.reduce d.1.2 d.2⟩

end Raw

end Hstar.Observation.Completion.Projection.CIC
