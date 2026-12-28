module

public import Hstar.Oracle.OpenSections
import Hstar.Oracle.OpenTranslate
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.HornFamilies

/-! # A finite combinatory basis for open substitution -/

@[expose] public section
namespace Hstar.Observation.Completion.Cut
variable {U : Type}

/-- Application, composition and pointwise application. The last three equations
handle projection through pairing and substitution under a binder. -/
structure Basis (U : Type) where
  ap : U → U → U
  dot : U → U → U
  sub : U → U → U
  i : U
  k : U
  ci : U
  pr : U
  unc : U
  nodeTag : U
  bindTag : U
  symbols : Atom → U
  right : ∀ x, dot x i = x
  assoc : ∀ x y z, dot (dot x y) z = dot x (dot y z)
  distribute : ∀ x y z, dot (sub x y) z = sub (dot x z) (dot y z)
  constant : ∀ x y, dot (ap k x) y = ap k x
  flip : ∀ x y, ap (ap ci x) y = ap y x
  select : ∀ x y f, ap (ap (ap pr x) y) f = ap (ap f x) y
  first : ∀ x y, ap (ap k x) y = x
  id : ∀ x, ap i x = x
  fst : ∀ x y, dot (ap ci k) (sub (dot pr x) y) = x
  snd : ∀ x y, dot (ap ci (ap k i)) (sub (dot pr x) y) = y
  under : ∀ x y, dot (ap unc x) y =
    ap unc (dot x (sub (dot pr (ap ci k)) (dot y (ap ci (ap k i)))))

namespace Basis
variable (b : Basis U)

def frame : Frame U where
  ident := b.i
  dot := b.dot
  pair x := b.ap (b.ap b.pr x)
  first := b.ap b.ci b.k
  rest := b.ap b.ci (b.ap b.k b.i)
  hd := b.ap (b.ap b.ci b.k)
  tl := b.ap (b.ap b.ci (b.ap b.k b.i))
  push x := b.sub (b.dot b.pr x)
  lit a := b.ap b.k (b.symbols a)
  node x y := b.dot (b.ap b.pr b.nodeTag) (b.sub (b.dot b.pr x) y)
  wrap x := b.dot (b.ap b.pr b.bindTag) (b.ap b.unc x)
  hd_pair x y := by rw [b.flip, b.select, b.first]
  tl_pair x y := by rw [b.flip, b.select, b.first, b.id]
  right := b.right
  assoc := b.assoc
  first_push := b.fst
  rest_push := b.snd
  lit_dot _ _ := b.constant _ _
  node_dot x y z := by rw [b.assoc, b.distribute, b.assoc]
  wrap_dot x y := by rw [b.assoc, b.under]

open OpenModel
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "C" => embed (Algebra.denote Term.c)
local notation "P" => embed (Algebra.denote Term.pair)

noncomputable def concrete : Basis Completion where
  ap := app
  dot := comp
  sub x := app (app S x)
  i := I
  k := K
  ci := app C I
  pr := P
  unc := embed abstractBody
  nodeTag := numeral 2
  bindTag := numeral 3
  symbols a := tag 1 (numeral a.tag)
  right := OpenModel.frame.right
  assoc := OpenModel.frame.assoc
  distribute x y z := by
    apply ext_app
    intro t
    simp only [comp_apply, subs_apply]
  constant x y := by
    apply ext_app
    intro t
    rw [comp_apply, k_apply, k_apply]
  flip x y := by rw [tran_apply, identity_apply]
  select := by exact Horn.pair_at
  first := by exact k_apply
  id := by exact Completion.identity_apply
  fst := OpenModel.frame.first_push
  snd := OpenModel.frame.rest_push
  under x y := by
    apply ext_app
    intro t
    apply ext_app
    intro u
    change app (app (comp (app (embed abstractBody) x) y) t) u =
      app (app (app (embed abstractBody) (comp x (push hd (comp y tl)))) t) u
    rw [comp_apply, OpenModel.body_at, OpenModel.body_at, comp_apply, push_at,
      hd_pair, comp_apply, tl_pair]

/-- The binder helper already has a composition and exchange expression. -/
theorem unc_apply (x : Completion) :
    app (embed abstractBody) x =
      app C (comp (app (embed (Algebra.denote Term.b)) x) P) := by
  apply ext_app
  intro a
  apply ext_app
  intro b
  rw [OpenModel.body_at, tran_apply, comp_apply]
  exact (comp_apply x (app P b) a).symm

theorem concrete_frame : concrete.frame = OpenModel.frame := rfl

open Ground
variable (m : Frame U)

/-- Only discard guards which follow from an exact judgment on the same fields. -/
def removed : Label → ℕ
  | .succ | .row | .disjoint | .addZ | .mulZ | .inst _ => 2
  | .add | .mul | .injective | .addS | .mulS | .lift _ => 3
  | .trans | .join => 4
  | _ => 0

def reduced (x y : U) (l : Label) : Clause U :=
  let c := Ground.rule m x y l
  ⟨c.inputs.drop (removed l), c.output⟩

def labels : List Label :=
  [.first, .shift, .lit .ident, .lit .join, .lit .zero, .lit .succ, .lit .add, .lit .mul,
   .lit .cast, .lit .test, .lit .row, .node, .wrap, .empty, .extend false, .extend true,
   .head false, .head true, .tail false false, .tail false true, .tail true false,
   .tail true true, .var false, .var true, .zero, .succ, .add, .mul, .collect, .row,
   .refl, .trans, .high, .low, .left, .right, .join, .curry, .uncurry, .classical,
   .lift false, .lift true, .adj false, .adj true, .inst false, .inst true,
   .counit false, .counit true, .probe, .bound, .apart, .diagonal, .eqRefl, .replace,
   .disjoint, .injective, .addZ, .addS, .mulZ, .mulS, .induct]

deriving instance DecidableEq for Ground.Label

theorem labels_cover (l : Label) : l ∈ labels := by
  cases l
  case' lit a => cases a
  case' tail b c => cases b <;> cases c
  all_goals try cases ‹Bool›
  all_goals decide

def lengths (f : Label → Clause Ground.Term) := labels.map fun l => (f l).inputs.length

theorem premise_counts :
    labels.length = 61 ∧
    (lengths (Ground.rule free free.first free.rest)).sum = 141 ∧
    (lengths (reduced free free.first free.rest)).sum = 98 := ⟨rfl,rfl,rfl⟩

theorem recover {db : U → Prop} (h : ∀ l x y, (reduced m x y l).valid db) :
    m.Rules db := by
  apply (rules_iff _ _).mpr
  intro l x y hs
  exact h l x y fun z hz => hs z (List.mem_of_mem_drop hz)

private theorem fits_fields {b : Bool} {x y : Completion}
    (h : db (Ground.fits OpenModel.frame b x y)) :
    db (ctx OpenModel.frame x) ∧ db (raw OpenModel.frame y) := by
  change OpenModel.frame.fits db b x y at h
  rw [Frame.fits, decode, payload] at h
  obtain ⟨_,g,p,_,e⟩ := h
  obtain ⟨rfl,rfl⟩ := pair_eq.mp (pair_eq.mp e).2
  exact ⟨(ctx_iff _).mpr ⟨g,rfl⟩, (raw_iff _).mpr ⟨p,rfl⟩⟩

private theorem seq_fields {x y z : Completion}
    (h : db (Ground.seq OpenModel.frame x y z)) :
    db (ctx OpenModel.frame x) ∧ db (raw OpenModel.frame y) ∧ db (raw OpenModel.frame z) := by
  change OpenModel.frame.seq db x y z at h
  rw [Frame.seq, decode, payload] at h
  obtain ⟨g,p,q,_,e⟩ := h
  obtain ⟨rfl,e'⟩ := pair_eq.mp e
  obtain ⟨rfl,rfl⟩ := pair_eq.mp e'
  exact ⟨(ctx_iff _).mpr ⟨g,rfl⟩, (raw_iff _).mpr ⟨p,rfl⟩, (raw_iff _).mpr ⟨q,rfl⟩⟩

theorem reduced_valid (l : Label) (x y : Completion) :
    (reduced OpenModel.frame x y l).valid db := by
  have h := (rules_iff _ _).mp model l x y
  cases l <;> try exact h
  all_goals
    simp only [reduced, removed, Ground.rule, Clause.valid, List.drop_succ_cons,
      List.drop_zero, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at h ⊢
    intro hs
    apply h
  all_goals
    first
    | exact ⟨(fits_fields hs).1, (fits_fields hs).2, hs⟩
    | exact ⟨(fits_fields hs.1).1, (fits_fields hs.1).2, (fits_fields hs.2).2, hs⟩
    | exact ⟨(fits_fields hs.2).1, (fits_fields hs.2).2, hs⟩
    | exact ⟨(seq_fields hs).1, (seq_fields hs).2.1, (seq_fields hs).2.2, hs⟩
    | exact ⟨(seq_fields hs.1).1, (seq_fields hs.1).2.1, (seq_fields hs.1).2.2,
        (seq_fields hs.2).2.2, hs⟩

def pack (xs : List U) (v : U) := xs.foldr b.frame.pair (b.ap b.k v)

def accepts (p : U → Prop) (x : U) := p (b.ap b.k x)

/-- The library consists of two-parameter facts. Only discharge has premises. -/
structure Closed (p : U → Prop) : Prop where
  start : ∀ l x y, p (b.pack (reduced b.frame x y l).inputs (reduced b.frame x y l).output)
  cut : ∀ a r, b.accepts p a → p (b.frame.pair a r) → p r

variable {b} {p : U → Prop}

theorem Closed.consume (h : b.Closed p) {xs : List U} {v : U}
    (hp : p (b.pack xs v)) (hs : ∀ a ∈ xs, b.accepts p a) : b.accepts p v := by
  induction xs with
  | nil => exact hp
  | cons a xs ih =>
    exact ih (h.cut a _ (hs a (by simp)) hp) (fun x hx => hs x (List.mem_cons_of_mem _ hx))

theorem Closed.expand (h : b.Closed p) : b.frame.Rules (b.accepts p) :=
  recover _ fun l x y hs => h.consume (h.start l x y) hs

/-- The interpretation uses no guard on the shared argument. -/
noncomputable def valid := Sections.valid A

theorem checked : concrete.Closed valid := by
  constructor
  · intro l x y
    change Sections.valid A (Sections.pack (reduced OpenModel.frame x y l).inputs
      (reduced OpenModel.frame x y l).output)
    rw [Sections.valid_pack]
    have h := reduced_valid l x y
    have hh (a b : Completion) :
        Sections.atom A (OpenModel.frame.pair a b) ↔ db (OpenModel.frame.pair a b) :=
      Sections.atom_pair A a b
    cases l <;> simp only [Clause.valid, reduced, Ground.rule, removed,
      List.drop_succ_cons, List.drop_zero, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, raw, ctx, lookup, fits, Ground.seq, hh] at h ⊢ <;>
      exact h
  intro a r ha hr xs v e hs
  have hit := (Sections.valid_const A a).mp ha
  exact hr (a :: xs) v (congrArg (pair a) e) (List.forall_mem_cons.mpr ⟨hit,hs⟩)

end Basis
end Hstar.Observation.Completion.Cut

namespace Hstar.Power
open Observation Completion Cut Ground

theorem basis_translation {U : Type} {b : Basis U} {p : U → Prop} (h : b.Closed p)
    {q : Pred []} (d : Deriv .full q) :
    b.accepts p (Ground.eval b.frame (statement q)) :=
  (ground_translation d).sound _ h.expand

theorem basis_sound (q : Pred [])
    (h : Basis.concrete.accepts Basis.valid (Ground.eval Basis.concrete.frame (statement q))) :
    Holds (Γ := []) (fun v => nomatch v) q := by
  have a := (Sections.valid_const A (Ground.eval OpenModel.frame (statement q))).mp h
  rw [statement, Ground.seq, ← free.enc_unit, eval_pair, eval_lit, eval_pair, Frame.empty,
    eval_pair, eval_lit, eval_pair, eval_enc, eval_enc, OpenModel.frame.enc_unit] at a
  exact open_sound q ((Sections.atom_pair _ _ _).mp a)

end Hstar.Power
