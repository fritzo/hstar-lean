module

public import Hstar.KernelQuote.Context
public import Hstar.KernelQuote.Replay
public import Hstar.KernelQuote.Separation
import Hstar.KernelQuote.ProjectionReduction
import Hstar.KernelQuote.Convergence

/-! # The limits of syntax erasure under two notions of equality -/

@[expose] public section
namespace Hstar.KernelQuote

open Observation (Behavior)
open Observation.Behavior
local notation "val" => (Algebra.denote (D := Behavior))
local infixl:70 " ▹ " => Term.app
local infixl:70 " ◇ " => Observation.Behavior.app

open Observation.Completion.Reflection.Work hiding embed
local notation "BOT" => Term.bottom

open Observation (Completion)

variable {s : Bundle} (R : Judgement) (q : Program → Term)

/-- A compositional encoding must respect the observations of all contexts.
No semantic or consistency hypothesis is needed here. -/
theorem provable_bound
    (frame : ∀ f : Frame, ∀ x y, Proves s (.eq (q x) (q y)) →
      Proves s (.eq (q (f.fill x)) (q (f.fill y))))
    (test : ∀ x y, Proves s (.eq (q x) (q y)) → ∀ g, R x g → R y g)
    {x y : Program} (h : Proves s (.eq (q x) (q y))) :
    view R x = view R y := by
  exact le_antisymm (greatest R (S := fun a b => Proves s (.eq (q a) (q b))) frame test h)
    (greatest R (S := fun a b => Proves s (.eq (q a) (q b))) frame test (.symm h))

/-- For a success judgment even unproved semantic order constrains erasure. -/
theorem semantic_bound (i : Head.rules ⊆ s) (j : Certified s)
    (frame : ∀ f : Frame, ∃ u : Term, ∀ x, val (q (f.fill x)) = val u ◇ val (q x))
    (test : ∀ g, ∃ d : Term, ∀ x, Proves s (.nle (d ▹ q x) BOT) ↔ R x g)
    {x y : Program} (h : val (q x) ≤ val (q y)) :
    view R x ≤ view R y := by
  refine greatest R (S := fun a b => val (q a) ≤ val (q b)) ?_ ?_ h
  · intro f a b e
    obtain ⟨u,k⟩ := frame f
    rw [k,k]
    exact app_mono le_rfl e
  intro a b e g h
  obtain ⟨d,k⟩ := test g
  rw [← k,Head.exact i j,app_value] at h ⊢
  exact fun z => h (le_bot_iff.mp ((app_mono (le_refl (val d)) e).trans z.le))

namespace Nameless
open Development
local notation "K" => Term.k

variable {α : Type} {f g x y : Expr α}

private theorem beta_step (t : Expr (Option α)) (ρ : α → Term) (a : Term) :
    Reduces (Expr.eval ρ t.abstractOptimized ▹ a) (Expr.eval (Expr.extend ρ a) t) := by
  have drop {t : Expr (Option α)} {u : Expr α} (h : t.lower = some u) :
      Expr.eval (Expr.extend ρ a) t = Expr.eval ρ u := by
    rw [← weaken_lower h, Table.substitute_rename]
    rfl
  induction t with
  | var i =>
    cases i
    · exact identity_apply _
    exact .single (.k _ _)
  | const => exact .single (.k _ _)
  | app f x i j =>
    cases p : f.lower <;> cases q : x.lower <;>
      simp only [Expr.abstractOptimized,p,q,Expr.eval]
    · exact .head (.s _ _ _) (i.app j)
    · rw [drop q]
      exact (Hstar.c_apply ..).trans (i.app_left _)
    · rw [drop p]
      exact (Hstar.b_apply ..).trans (j.app_right _)
    rw [drop p,drop q]
    exact .single (.k _ _)

/-- No substitution of closed terms permits separation by common arguments. -/
private def Inseparable (f g : Expr α) := ∀ ρ : α → Term, ¬ Apart (Expr.eval ρ f) (Expr.eval ρ g)

private theorem pull {u v w z : Term} (p : List Term) (a : Reduces (spine u p) w)
    (b : Reduces (spine v p) z) (h : Apart w z) : Apart u v := by
  intro x y
  obtain ⟨q,i,j⟩ := h x y
  refine ⟨p ++ q,?_⟩
  simp only [spine,List.foldl_append]
  exact ⟨(spine_le a q).trans i,(spine_le b q).trans j⟩

private theorem parts (h : Inseparable (pair f x) (pair g y)) : Inseparable f g ∧ Inseparable x y :=
  ⟨fun ρ e => h ρ (pull [K,K] (left ..) (left ..) e),
   fun ρ e => h ρ (pull [K,K ▹ Term.identity] (right ..) (right ..) e)⟩

private theorem bare {a b : QuotedTree} (h : Inseparable (α := α) (data a) (data b)) : a = b := by
  by_contra e
  exact h (fun _ => K) fun u v => ⟨_,separate e u v⟩

private theorem tags {m n : Nat} (h : Inseparable (tag m x) (tag n y)) : m = n ∧ Inseparable x y := by
  have a := congrArg TreeCode.getNat (bare (parts h).1)
  rw [TreeCode.getNat_nat,TreeCode.getNat_nat] at a
  exact ⟨Option.some.inj a,(parts h).2⟩

private theorem pair_ne (f x : Term) : Apart (Term.quotedNode ▹ f ▹ x) K :=
  fun a b => ⟨[b,K ▹ (K ▹ a)],(node_step ..).trans (skip ..),.single (.k _ _)⟩

private theorem ne_pair (f x : Term) : Apart K (Term.quotedNode ▹ f ▹ x) :=
  fun a b => ⟨[a,K ▹ (K ▹ b)],.single (.k _ _),(node_step ..).trans (skip ..)⟩

private theorem vars {i j : α} (h : Inseparable (.var i) (.var j)) : i = j := by
  classical
  by_contra d
  apply h (fun a => if a = i then K else Term.quotedNode ▹ K ▹ K)
  simpa [Expr.eval,Ne.symm d] using ne_pair K K

private theorem ref_pair {i : α} (h : Inseparable (.var i) (pair f x)) : False :=
  h (fun _ => K) (ne_pair _ _)

private theorem pair_ref {i : α} (h : Inseparable (pair f x) (.var i)) : False :=
  h (fun _ => K) (pair_ne _ _)

private theorem body {a b : Expr (Option α)} (h : Inseparable a.abstractOptimized b.abstractOptimized) :
    Inseparable a b := by
  intro ρ e
  apply h (fun i => ρ (some i))
  apply pull [ρ none] (beta_step a ..) (beta_step b ..)
  rwa [show Expr.extend (fun i => ρ (some i)) (ρ none) = ρ from
    funext fun i => by cases i <;> rfl]

private theorem unbind {u v : Expr Input} {p : Input} (h : Inseparable (bindInput p u) (bindInput p v)) :
    Inseparable u v := by
  intro ρ
  have k := body h (Expr.extend ρ (ρ p))
  simp only [Table.substitute_rename] at k
  have j : Expr.extend ρ (ρ p) ∘ (fun a : Input => if a = p then none else some a) = ρ := by
    funext a
    by_cases d : a = p <;> simp [d, Expr.extend]
  rwa [j] at k

private theorem unlink_below {ps : List Input} {u v : Expr Input} {p q : Program}
    (a : link ps u = some p) (b : link ps v = some q)
    (h : ¬ Apart p.close q.close) : Inseparable u v := by
  have k : Inseparable (ps.foldr bindInput u) (ps.foldr bindInput v) := by
    intro ρ
    rw [← linked a,← linked b,Table.substitute_rename,Table.substitute_rename]
    rwa [show ρ ∘ (Empty.elim : Empty → Input) = Empty.elim from funext fun i => nomatch i]
  clear a b
  induction ps with
  | nil => exact k
  | cons _ _ i => exact i (unbind k)

private def Rigid (p q : Option (Expr α)) :=
  ∀ ⦃x y⦄, p = some x → q = some y → Inseparable x y → x = y

private theorem nonpair (h : Inseparable (pair f x) (data .leaf)) : False :=
  h (fun _ => K) (pair_ne _ _)

private theorem notnode (h : Inseparable (data .leaf) (pair f x)) : False :=
  h (fun _ => K) (ne_pair _ _)

private theorem vr {i : α} (h : Inseparable (Expr.var i) (data .leaf)) : False :=
  h (fun _ => Term.quotedNode ▹ K ▹ K) (pair_ne K K)

private theorem rv {i : α} (h : Inseparable (data .leaf) (Expr.var i)) : False :=
  h (fun _ => Term.quotedNode ▹ K ▹ K) (ne_pair K K)

private theorem rigidLevel (s : Scope α) (a b : Lean.Level) : Rigid (level s a) (level s b) := by
  induction a generalizing b <;> cases b <;> intro u v a b h <;>
    simp only [level,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at a b
  all_goals try contradiction
  all_goals
    repeat obtain ⟨_,_,a⟩ := a
    repeat obtain ⟨_,_,b⟩ := b
    try first
    | rfl
    | exact congrArg Expr.var (vars h)
    | exact (vr h).elim
    | exact (rv h).elim
    | exact (ref_pair h).elim
    | exact (pair_ref h).elim
    | exact (notnode h).elim
    | exact (nonpair h).elim
    | exact (by have d := (tags h).1; contradiction)
  case succ.succ =>
    rename_i _ i _ _ e _ j
    exact congrArg (tag _) (i _ e j (tags h).2)
  case max.max | imax.imax =>
    rename_i _ _ i j _ _ _ a _ b _ c _ d
    have z := parts (tags h).2
    exact congrArg (tag _) (congrArg₂ pair (i _ a c z.1) (j _ b d z.2))

private theorem rigidLevels (s : Scope α) (a b : List Lean.Level) : Rigid (levels s a) (levels s b) := by
  induction a generalizing b <;> cases b <;> intro u v a b h <;>
    simp only [levels,Bind.bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at a b
  all_goals
    repeat obtain ⟨_,_,a⟩ := a
    repeat obtain ⟨_,_,b⟩ := b
    try first | rfl | exact (nonpair h).elim | exact (notnode h).elim
  rename_i _ _ i _ _ _ a _ b _ c _ d
  exact congrArg₂ pair (rigidLevel _ _ _ a c (parts h).1) (i _ b d (parts h).2)

/-- The same constructor can be compared field by field. To compare bodies,
supply the same arbitrary argument to the two actual functions. -/
private theorem rigidExpr (s : Scope α) (x y : Lean.Expr) :
    Rigid (translate s x) (translate s y) := by
  induction x generalizing α y
  case mdata _ _ i => exact i _ y
  all_goals
    induction y generalizing α
    case mdata _ _ i => exact i s
    all_goals
      intro u v a b h
      simp only [translate,Bind.bind,bind,pure,Functor.map,Option.bind_eq_some_iff,
        Option.map_eq_some_iff,Option.some.injEq] at a b
  all_goals try contradiction
  all_goals
    repeat obtain ⟨_,_,a⟩ := a
    repeat obtain ⟨_,_,b⟩ := b
    try first
    | exact congrArg Expr.var (vars h)
    | exact (ref_pair h).elim
    | exact (pair_ref h).elim
    | exact (by have d := (tags h).1; contradiction)
  all_goals apply congrArg (tag _)
  case sort.sort =>
    rename_i _ a _ b
    exact rigidLevel _ _ _ a b (tags h).2
  case const.const =>
    rename_i _ a _ b
    have e := parts (tags h).2
    exact congrArg₂ pair (congrArg Expr.var (vars e.1)) (rigidLevels _ _ _ a b e.2)
  case app.app =>
    rename_i i j _ _ _ _ _ a _ b _ c _ d
    have e := parts (tags h).2
    exact congrArg₂ pair (i _ _ a c e.1) (j _ _ b d e.2)
  case lam.lam | forallE.forallE =>
    rename_i i j _ _ _ _ _ _ _ a _ b _ c _ d
    obtain ⟨_,b,rfl⟩ := b
    obtain ⟨_,d,rfl⟩ := d
    have e := parts (tags h).2
    exact congrArg₂ pair (i _ _ a c e.1) (congrArg _ (j _ _ b d (body e.2)))
  case letE.letE =>
    rename_i i j k _ _ _ _ _ _ _ _ _ a _ b _ c _ d _ e _ f
    obtain ⟨_,c,rfl⟩ := c
    obtain ⟨_,f,rfl⟩ := f
    have t := parts (tags h).2
    have v := parts t.2
    have z := parts v.2
    exact congrArg₂ pair (i _ _ a d t.1) (congrArg₂ pair (j _ _ b e v.1)
      (congrArg₂ pair (congrArg data (bare z.1)) (congrArg _ (k _ _ c f (body z.2)))))
  case lit.lit => exact congrArg data (bare (tags h).2)
  case proj.proj =>
    rename_i i _ _ _ _ _ a _ b
    have e := parts (tags h).2
    exact congrArg₂ pair (congrArg Expr.var (vars e.1)) (i _ _ a b e.2)

end Nameless

open Development
variable {sig : Signature} {x y : Lean.Expr} {p q : Program}

/-- Distinct canonical Lean expressions can be distinguished by applying their live
programs to common arguments. No wire decoder or semantic hypothesis is required. -/
theorem separate_live (i : sig.quote x = some p) (j : sig.quote y = some q)
    (d : canonical x ≠ canonical y) : Apart p.close q.close := by
  by_contra h
  obtain ⟨u,a,b⟩ := Option.bind_eq_some_iff.mp i
  obtain ⟨v,c,e⟩ := Option.bind_eq_some_iff.mp j
  have k := Nameless.rigidExpr ⟨id,[]⟩ x y a c (Nameless.unlink_below b e h)
  subst v
  exact d ((exact_erasure i j).mp (Option.some.inj (b.symm.trans e)))

/-- Four rules suffice to derive non-order in either direction. -/
theorem live_signed {s : Bundle} (a : Spine.rules ⊆ s) (b : Certified s)
    (i : sig.quote x = some p) (j : sig.quote y = some q) :
    Proves s (.nle p.close q.close) ↔ canonical x ≠ canonical y := by
  refine ⟨fun h e => ?_, fun d => (separate_live i j d).negative a⟩
  cases (exact_erasure i j).mpr e
  exact h.sound b le_rfl

theorem live_order (i : sig.quote x = some p) (j : sig.quote y = some q) :
    Observation.Completion.DataTerms.value p.close ≤ Observation.Completion.DataTerms.value q.close ↔
      canonical x = canonical y := by
  constructor
  · intro h
    by_contra d
    exact ((live_signed (fun _ k => k) Spine.certified i j).mpr d).sound Spine.certified h
  intro e
  cases (exact_erasure i j).mpr e
  exact le_rfl

/-- Even an uncertified extension cannot merge distinct translations without
proving every equation. -/
theorem live_equality {s : Bundle} (a : Spine.rules ⊆ s) (b : Nontrivial s)
    (i : sig.quote x = some p) (j : sig.quote y = some q) :
    Proves s (.eq p.close q.close) ↔ canonical x = canonical y := by
  constructor
  · intro h
    by_contra d
    exact b ((separate_live i j d).collapse a h)
  intro e
  cases (exact_erasure i j).mpr e
  exact .refl _

end Hstar.KernelQuote
