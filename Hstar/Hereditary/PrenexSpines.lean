module

public import Hstar.Hereditary.Casts
public import Hstar.Hereditary.Forwarding
public import Hstar.Polynomial.Inhabitants

/-!
# Tagged probe pairs for several type atoms

Each atom `i` receives the exact pair obtained by composing the ranked
forwarding pair with a Scott injection `inj i` and its projection `proj i`.
The projection at `i` applies the identity handler at `i` and TOP at every
other tag. So the pairs cancel exactly and reject each other's sections.
The list forms of the multi-atom action and logical relation follow the
one-atom case in `TypedSpines`.
-/

@[expose] public section

namespace Hstar.Hereditary.Tagged

open Observation (Behavior)
open Observation.Behavior

local notation "TOP" => (Top.top : Behavior)
open Forwarding

variable {α : Type}

/-! ## Spines of multi-atom types -/

def domains : ProbeType α → List (ProbeType α)
  | .atom _ => []
  | .arrow a b => a :: domains b

def typeSize : ProbeType α → Nat
  | .atom _ => 0
  | .arrow a b => typeSize a + typeSize b + 1

theorem domains_length_le (t : ProbeType α) : (domains t).length ≤ typeSize t := by
  induction t with
  | atom => exact le_rfl
  | arrow a b _ ih =>
    simp only [domains, typeSize, List.length_cons]
    omega

theorem domain_size_lt {a b : ProbeType α} (h : a ∈ domains b) : typeSize a < typeSize b := by
  induction b with
  | atom => cases h
  | arrow u v _ ih =>
    rcases List.mem_cons.mp h with rfl | ha
    · simp only [typeSize]; omega
    · have := ih ha
      simp only [typeSize]; omega

inductive RelatedArgs (sec : α → Behavior) :
    List (ProbeType α) → List Behavior → List Behavior → Prop
  | nil : RelatedArgs sec [] [] []
  | cons {t : ProbeType α} {ts : List (ProbeType α)} {x y : Behavior} {xs ys : List Behavior} :
      RelWith sec t x y → RelatedArgs sec ts xs ys → RelatedArgs sec (t :: ts) (x :: xs) (y :: ys)

theorem RelatedArgs.lengths {sec : α → Behavior} {ts : List (ProbeType α)} {xs ys : List Behavior}
    (h : RelatedArgs sec ts xs ys) : xs.length = ts.length ∧ ys.length = ts.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

theorem rel_iff_args (sec : α → Behavior) (t : ProbeType α) (x y : Behavior) :
    RelWith sec t x y ↔ ∀ xs ys, RelatedArgs sec (domains t) xs ys →
      RelWith sec (.atom t.resultAtom) (applyList x xs) (applyList y ys) := by
  induction t generalizing x y with
  | atom a =>
    refine ⟨fun h _ _ hargs => ?_, fun h => h [] [] .nil⟩
    cases hargs
    exact h
  | arrow a b _ ih =>
    constructor
    · intro h xs ys hr
      cases hr with
      | cons ha hb => exact (ih _ _).mp (h _ _ ha) _ _ hb
    · intro h u v huv
      apply (ih _ _).mpr
      intro xs ys hxs
      exact h (u :: xs) (v :: ys) (.cons huv hxs)

/-- Change the types of a prefix of a related argument list. -/
theorem RelatedArgs.map_prefix {sec : α → Behavior} {src : List (ProbeType α)}
    {xs ys : List Behavior}
    (h : RelatedArgs sec src xs ys) (dst : List (ProbeType α)) (hlen : dst.length ≤ src.length)
    (enc dec : ProbeType α → Behavior → Behavior)
    (hchange : ∀ a ∈ src, ∀ b ∈ dst, ∀ x y, RelWith sec a x y → RelWith sec b x (dec b (enc a y))) :
    RelatedArgs sec dst (xs.take dst.length) (List.zipWith dec dst (List.zipWith enc src ys)) := by
  induction h generalizing dst with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    exact .nil
  | @cons a as x y xs ys hxy ht ih =>
    cases dst with
    | nil => exact .nil
    | cons b bs =>
      exact .cons (hchange a (by simp) b (by simp) x y hxy)
        (ih bs (Nat.le_of_succ_le_succ hlen)
          (fun a ha b hb x y hxy => hchange a (List.mem_cons_of_mem _ ha) b
            (List.mem_cons_of_mem _ hb) x y hxy))

theorem probe_retract_args (ρ : α → PairData) (t : ProbeType α) (x : Behavior)
    (xs : List Behavior) (h : xs.length = (domains t).length) :
    applyList (app (probePair ρ t).1 x) xs =
      app (ρ t.resultAtom).1
        (applyList x (List.zipWith (fun a u => app (probePair ρ a).2 u) (domains t) xs)) := by
  induction t generalizing x xs with
  | atom a => obtain rfl := List.length_eq_zero_iff.mp h; rfl
  | arrow a b _ ih =>
    cases xs with
    | nil => cases h
    | cons u xs =>
      change applyList (app (app (probePair ρ (.arrow a b)).1 x) u) xs = _
      rw [probe_retract_at]
      exact ih (app x (app (probePair ρ a).2 u)) xs (Nat.succ.inj h)

theorem probe_section_args (ρ : α → PairData) (t : ProbeType α) (x : Behavior)
    (xs : List Behavior) (h : xs.length = (domains t).length) :
    applyList (app (probePair ρ t).2 x) xs =
      app (ρ t.resultAtom).2
        (applyList x (List.zipWith (fun a u => app (probePair ρ a).1 u) (domains t) xs)) := by
  induction t generalizing x xs with
  | atom a => obtain rfl := List.length_eq_zero_iff.mp h; rfl
  | arrow a b _ ih =>
    cases xs with
    | nil => cases h
    | cons u xs =>
      change applyList (app (app (probePair ρ (.arrow a b)).2 x) u) xs = _
      rw [probe_section_at]
      exact ih (app x (app (probePair ρ a).1 u)) xs (Nat.succ.inj h)

/-! ## Scott tags -/

variable {n : Nat}

/-- The Scott injection `λx k_0 ... k_(n-1). k_i x`. -/
def injTerm (i : Fin n) : Term := Polynomial.constructorOperator i 1

def inj (i : Fin n) (x : Behavior) : Behavior := app (Algebra.denote (injTerm i)) x

theorem inj_cases (i : Fin n) (x : Behavior) (env : Fin n → Behavior) :
    applyList (inj i x) (List.ofFn env).reverse = app (env i) x :=
  Polynomial.constructorOperator_apply i [x] rfl env

theorem inj_mono (i : Fin n) {x y : Behavior} (h : x ≤ y) : inj i x ≤ inj i y :=
  app_mono le_rfl h

/-- The handler which accepts tag `i` and rejects the other tags. -/
def handlerTerm (i j : Fin n) : Term := if j = i then .identity else .top

def handler (i j : Fin n) : Behavior := Algebra.denote (handlerTerm i j)

def projTerm (i : Fin n) : Term :=
  Expr.closeFin (evaluate (List.ofFn (handlerTerm i)).reverse).bindFin

def proj (i : Fin n) : Behavior := Algebra.denote (projTerm i)

theorem proj_apply (i : Fin n) (x : Behavior) :
    app (proj i) x = applyList x (List.ofFn (handler i)).reverse := by
  simp only [proj, projTerm, Expr.denote_closeFin, Expr.eval_bindFin_apply, evaluate,
    Expr.eval_foldl_app, Algebra.eval, Fin.cases_zero, Function.comp_def,
    List.map_reverse, List.map_ofFn]
  rfl

theorem proj_inj (i j : Fin n) (x : Behavior) :
    app (proj i) (inj j x) = if j = i then x else TOP := by
  rw [proj_apply, inj_cases]
  by_cases h : j = i
  · simp only [handler, handlerTerm, h, ↓reduceIte, Observation.Behavior.identity_apply]
  · simp only [handler, handlerTerm, h, ↓reduceIte, denote_top, top_apply]

theorem proj_inj_self (i : Fin n) (x : Behavior) : app (proj i) (inj i x) = x := by
  rw [proj_inj, ite_eq_left rfl]

theorem proj_top (i : Fin n) : app (proj i) TOP = TOP := by
  rw [proj_apply, applyList_top]

theorem proj_sup (i : Fin n) (x y : Behavior) :
    app (proj i) (x ⊔ y) = app (proj i) x ⊔ app (proj i) y := by
  rw [proj_apply, proj_apply, proj_apply, applyList_sup]

theorem proj_mono (i : Fin n) {x y : Behavior} (h : x ≤ y) : app (proj i) x ≤ app (proj i) y :=
  app_mono le_rfl h

/-- A tagged value below `x` is projected to TOP at any other tag. -/
theorem proj_ge_inj (i j : Fin n) (x y : Behavior) (h : inj j x ≤ y) :
    (if j = i then x else TOP) ≤ app (proj i) y := by
  rw [← proj_inj]
  exact proj_mono i h

/-! ## The tagged assignment -/

/-- Atom `i` is retracted by `proj i ∘ retract` and sectioned by `sectionMap ∘ inj i`. -/
def assign (p : Layout) (rank : Nat) (i : Fin n) : PairData :=
  (Algebra.comp (proj i) (retract (p := p) rank),
    Algebra.comp (sectionMap (p := p) rank) (Algebra.denote (injTerm i)))

theorem assign_retract_apply (p : Layout) (rank : Nat) (i : Fin n) (x : Behavior) :
    app (assign p rank i).1 x = app (proj i) (observe (p := p) rank none x) := by
  change app (Algebra.comp (proj i) (retract (p := p) rank)) x = _
  rw [Observation.Behavior.comp_apply, retract_apply]

theorem assign_section_apply (p : Layout) (rank : Nat) (i : Fin n) (x : Behavior) :
    app (assign p rank i).2 x = packet (guards p (rank + 1)) none (inj i x) := by
  change app (Algebra.comp (sectionMap (p := p) rank) (Algebra.denote (injTerm i))) x = _
  rw [Observation.Behavior.comp_apply]
  rfl

theorem assign_cancel {p : Layout} (hw : 0 < p.worlds) (rank : Nat) (i : Fin n) (x : Behavior) :
    app (assign p rank i).1 (app (assign p rank i).2 x) = x := by
  change app (Algebra.comp (proj i) (retract (p := p) rank))
    (app (Algebra.comp (sectionMap (p := p) rank) (Algebra.denote (injTerm i))) x) = x
  rw [Observation.Behavior.comp_apply, Observation.Behavior.comp_apply]
  change app (proj i) (app (retract (p := p) rank) (app (sectionMap (p := p) rank) (inj i x))) = x
  rw [cancel hw, proj_inj_self]

theorem assign_admissible {p : Layout} (hw : 0 < p.worlds) (rank : Nat) (i : Fin n) :
    Algebra.Admissible (assign p rank i).1 (assign p rank i).2 :=
  (Algebra.admissible_iff _ _).mpr (fun x => (assign_cancel hw rank i x).le)

/-- Distinct atoms reject each other's sections. -/
theorem assign_reject {p : Layout} (hw : 0 < p.worlds) (rank : Nat) {i j : Fin n} (h : j ≠ i)
    (x : Behavior) : app (assign p rank i).1 (app (assign p rank j).2 x) = TOP := by
  change app (Algebra.comp (proj i) (retract (p := p) rank))
    (app (Algebra.comp (sectionMap (p := p) rank) (Algebra.denote (injTerm j))) x) = TOP
  rw [Observation.Behavior.comp_apply, Observation.Behavior.comp_apply]
  change app (proj i) (app (retract (p := p) rank) (app (sectionMap (p := p) rank) (inj j x))) = TOP
  rw [cancel hw, proj_inj, ite_eq_right h]

def rProbe (p : Layout) (rank : Nat) (t : ProbeType (Fin n)) (x : Behavior) : Behavior :=
  app (probePair (assign p rank) t).1 x

def sProbe (p : Layout) (rank : Nat) (t : ProbeType (Fin n)) (x : Behavior) : Behavior :=
  app (probePair (assign p rank) t).2 x

theorem rProbe_args (p : Layout) (rank : Nat) (t : ProbeType (Fin n)) (x : Behavior)
    (xs : List Behavior) (h : xs.length = (domains t).length) :
    applyList (rProbe p rank t x) xs =
      app (proj t.resultAtom)
        (observe (p := p) rank none (applyList x (List.zipWith (sProbe p rank) (domains t) xs))) := by
  rw [rProbe, probe_retract_args _ t x xs h, assign_retract_apply]
  rfl

theorem sProbe_args (p : Layout) (rank : Nat) (t : ProbeType (Fin n)) (x : Behavior)
    (xs : List Behavior) (h : xs.length = (domains t).length) :
    applyList (sProbe p rank t x) xs =
      packet (guards p (rank + 1)) none
        (inj t.resultAtom (applyList x (List.zipWith (rProbe p rank) (domains t) xs))) := by
  rw [sProbe, probe_section_args _ t x xs h, assign_section_apply]
  rfl

def typedEntry (p : Layout) (rank : Nat) (t : ProbeType (Fin n)) (x : Behavior) : Encoded p where
  value := sProbe p rank t x
  arity := (domains t).length
  rank := rank + 1
  tag := none
  marker_arity h := False.elim (h rfl)
  payload xs := inj t.resultAtom (applyList x (List.zipWith (rProbe p rank) (domains t) xs))
  apply_exact xs h := sProbe_args p rank t x xs h

/-! ## Answers at a tagged atom -/

/-- `AnswerBound` after projecting the probe's answer at the expected atom. -/
def TagBound (sec : Fin n → Behavior) (k : Fin n) (pending : List Behavior)
    (source dest : Behavior) : Prop :=
  AnswerBound (sec k) pending source (app (proj k) dest)

theorem TagBound.join {sec : Fin n → Behavior} {k : Fin n} {pending : List Behavior}
    {a b c d : Behavior} (ha : TagBound sec k pending a c) (hb : TagBound sec k pending b d) :
    TagBound sec k pending (a ⊔ b) (c ⊔ d) := by
  unfold TagBound at *
  rw [proj_sup]
  exact ha.join hb

theorem TagBound.abstract (sec : Fin n → Behavior) (k : Fin n) (pending : List Behavior)
    (source dest : Behavior)
    (h : ∀ y, TagBound sec k (pending ++ [y]) (app source y) dest) :
    TagBound sec k pending source dest :=
  AnswerBound.abstract _ _ _ _ h

theorem TagBound.mono_right {sec : Fin n → Behavior} {k : Fin n} {pending : List Behavior}
    {x y z : Behavior} (h : TagBound sec k pending x y) (hyz : y ≤ z) :
    TagBound sec k pending x z :=
  AnswerBound.mono_right h (proj_mono k hyz)

theorem TagBound.top {sec : Fin n → Behavior} {k : Fin n} {pending : List Behavior}
    {x : Behavior} : TagBound sec k pending x TOP :=
  Or.inr (proj_top k)

/-- A related typed answer, tagged by its own atom, bounds any source below it. -/
theorem TagBound.of_rel {sec : Fin n → Behavior} {k j : Fin n} {pending : List Behavior}
    {source x y dest : Behavior} (hr : RelWith sec (.atom j) x y)
    (hsrc : source ≤ applyList x pending) (hdest : inj j y ≤ dest) :
    TagBound sec k pending source dest := by
  have hp := proj_ge_inj k j y dest hdest
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl] at hp
    rcases hr with hr | hr
    · exact Or.inl (hsrc.trans (applyList_mono (hr.trans (app_mono le_rfl hp)) _))
    · exact Or.inr (_root_.le_top.antisymm (hr ▸ hp))
  · rw [ite_eq_right hjk] at hp
    exact Or.inr (_root_.le_top.antisymm hp)

/-- Compare a typed variable at a different expected type. A wrong arity
or a wrong result atom raises it, and matching spines recurse on strictly
smaller domain types. -/
theorem rel_probe_variable {p : Layout} (rank limit : Nat) (w : Fin p.worlds)
    (hwidth : limit ≤ p.width) (sec : Fin n → Behavior) (a b : ProbeType (Fin n))
    (x y : Behavior) (ha : typeSize a ≤ limit) (hb : typeSize b ≤ limit)
    (h : RelWith sec a x y) : RelWith sec b x (rProbe p rank b (sProbe p rank a y)) := by
  apply (rel_iff_args sec b _ _).mpr
  intro xs ys hs
  rw [rProbe_args _ _ _ _ _ hs.lengths.2]
  let zs := List.zipWith (sProbe p rank) (domains b) ys
  let e := typedEntry p rank a y
  let l := (domains a).length
  have hl : l ≤ p.width := (domains_length_le a).trans (ha.trans hwidth)
  have hz : zs.length = (domains b).length := by simp [zs, hs.lengths.2]
  have hzw : zs.length ≤ p.width := hz.le.trans ((domains_length_le b).trans (hb.trans hwidth))
  change RelWith sec (.atom b.resultAtom) (applyList x xs)
    (app (proj b.resultAtom) (observe (p := p) rank none (applyList e.value zs)))
  by_cases he : zs.length = l
  · have hh : RelatedArgs sec (domains a) xs
        (List.zipWith (rProbe p rank) (domains a) zs) := by
      have hm := hs.map_prefix (domains a) (by omega) (sProbe p rank) (rProbe p rank)
        (fun c hc d hd u v huv => rel_probe_variable rank limit w hwidth sec c d u v
          ((domain_size_lt hc).le.trans hb) ((domain_size_lt hd).le.trans ha) huv)
      rwa [List.take_of_length_le (by rw [hs.lengths.1]; omega)] at hm
    have hr := (rel_iff_args sec a x y).mp h _ _ hh
    have hv := e.apply_exact zs he
    have hdest : inj a.resultAtom (applyList y (List.zipWith (rProbe p rank) (domains a) zs)) ≤
        observe (p := p) rank none (applyList e.value zs) := by
      rw [hv]
      apply le_trans ?_ (observe_lower rank none _ w)
      rw [probeStack, packet_apply]
      exact le_sup_left
    have hb' := TagBound.of_rel (k := b.resultAtom) (pending := []) hr le_rfl hdest
    rcases hb' with hb' | hb'
    · exact Or.inl hb'
    · exact Or.inr hb'
  · have hw : 0 + e.arity ≤ p.width := by change 0 + l ≤ p.width; omega
    have hne : zs.length ≠ 0 + e.arity := by change zs.length ≠ 0 + l; omega
    have ht := e.unaligned zs rank w none 0 hw hzw hne
    simp only [List.drop_zero] at ht
    rw [show observe (p := p) rank none (applyList e.value zs) = TOP from
      _root_.le_top.antisymm (ht.ge.trans (observe_lower rank none _ w)), proj_top]
    exact Or.inr rfl
termination_by typeSize a + typeSize b
decreasing_by
  have hc' := domain_size_lt hc
  have hd' := domain_size_lt hd
  omega

end Hstar.Hereditary.Tagged
