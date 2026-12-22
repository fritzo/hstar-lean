module

public import Hstar.GenericABind.ProbePlan
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn
import Hstar.AdjointPairs
public import Hstar.ScopedExpr
import Hstar.GenericABind.Basis
import Mathlib.Order.CompleteLattice.Basic

/-! Forwarding through one fresh pair suffices for each field in the
finite head-replay plans. -/

@[expose] public section

namespace Hstar.AConstructor

open Observation (Behavior Completion)
open Observation.Behavior
open ABindFieldBoxes
open GenericABind (PlannedTest fieldSelectorAt fieldSelectorAt_apply completeFields
  completeFields_length completeFields_slot fieldProbe)

def argsExpr {n : Nat} (width : Nat) (i : Fin width)
    (x value : Expr (Fin n)) : Expr (Fin n) :=
  (List.ofFn (fun j : Fin width => if j = i then value else .const .top)).foldl Expr.app x

def fields {n : Nat} (i : Fin n) (value : Behavior) : List Behavior :=
  List.ofFn (fun j : Fin n => if j = i then value else ⊤)

private theorem argsExpr_eval {n : Nat} (width : Nat) (i : Fin width)
    (x value : Expr (Fin n)) (env : Fin n → Behavior) :
    Algebra.eval env (argsExpr width i x value) =
      applyList (Algebra.eval env x) (fields i (Algebra.eval env value)) := by
  rw [argsExpr, Expr.eval_foldl_app, List.map_ofFn, fields]
  apply congrArg (applyList (Algebra.eval env x))
  apply List.ofFn_inj.mpr
  funext j
  by_cases hj : j = i <;> simp [hj, Algebra.eval, denote_top]

def feedTerm (n : Nat) (i : Fin n) : Term :=
  (argsExpr n i (.var 1 : Expr (Fin 2)) (.var 0)).bindAll

def feed (n : Nat) (i : Fin n) : Behavior := Algebra.denote (feedTerm n i)

theorem feed_apply (n : Nat) (i : Fin n) (x w : Behavior) :
    app (app (feed n i) x) w = applyList x (fields i w) := by
  have h := Expr.bindAll_apply (argsExpr n i (.var 1) (.var 0))
    (Fin.cases w (Fin.cases x Fin.elim0))
  rw [argsExpr_eval] at h
  exact h

def postOperator (n : Nat) : Behavior :=
  Nat.rec (Algebra.denote .identity) (fun _ post => Algebra.comp (Algebra.denote .b) post) n

theorem postOperator_apply (n : Nat) (r : Behavior) :
    app (postOperator n) r = Polynomial.post n r := by
  induction n with
  | zero => exact Behavior.identity_apply _
  | succ n ih =>
    change app (Algebra.comp (Algebra.denote .b) (postOperator n)) r = _
    rw [Behavior.comp_apply, ih]
    rfl

def project (n : Nat) (i : Fin n) : Behavior :=
  Algebra.comp (evalAt (Algebra.denote ((Expr.var i.rev.castSucc :
    Expr (Fin (n + 1))).abstractAll)))
    (postOperator (n + 1))

theorem project_apply (n : Nat) (i : Fin n) (r : Behavior) :
    app (project n i) r = fieldSelectorAt n i r := by
  rw [project, Behavior.comp_apply, evalAt_apply, postOperator_apply, GenericABind.fieldSelectorAt_def]

def callbackBody : Expr (Fin 5) :=
  .app (.app (.app (.var 4) (.var 2)) (.app (.var 0) (.const .bottom)))
    (.app (.var 3) (.var 1))

def callbackTerm : Term := callbackBody.bindAll

-- Use a callback whose two arguments always come from the same pair.
def forwardBody : Expr (Fin 4) :=
  .app (.var 3) (.app (.app (.app (.const callbackTerm) (.var 2)) (.var 1)) (.var 0))

def forwardTerm : Term := forwardBody.bindAll

def forward (a u v : Behavior) : Behavior :=
  app (app (app (Algebra.denote forwardTerm) a) u) v

def callback (u v x : Behavior) : Behavior :=
  app (app (app (Algebra.denote callbackTerm) u) v) x

theorem callback_apply (u v x r s : Behavior) :
    app (app (callback u v x) r) s = app (app (app u x) (app s ⊥)) (app v r) := by
  rw [← denote_bottom]
  have h := Expr.bindAll_apply callbackBody
    (Fin.cases s (Fin.cases r (Fin.cases x (Fin.cases v (Fin.cases u Fin.elim0)))))
  exact h

theorem forward_apply (a u v x : Behavior) : app (forward a u v) x = app a (callback u v x) := by
  have h := Expr.bindAll_apply forwardBody (Fin.cases x (Fin.cases v (Fin.cases u (Fin.cases a Fin.elim0))))
  exact h

def forwardTest (a : Behavior) (n : Nat) (i : Fin n) : Behavior :=
  forward a (feed n i) (project n i)

theorem app_eq_bot_of_embed_le_A {a : Behavior}
    (ha : Completion.embed a ≤ Completion.A) (f : Behavior)
    (hf : ∀ r s, Algebra.Admissible r s → app (app f r) s = ⊥) : app a f = ⊥ := by
  obtain ⟨t, ht⟩ := exists_term f
  rw [Behavior.denote_eq] at ht
  by_contra hn
  have htrace : [Observation.Code.ofTerm t] ∈ a.traces :=
    (trace_iff_applyList_ne_bot _ _).mpr (by simpa only [ht, List.map_cons, List.map_nil, applyList] using hn)
  obtain ⟨r, s, hs, hpos⟩ := (Completion.mem_A _).mp (ha htrace)
  have hne := (trace_iff_applyList_ne_bot _ _).mp hpos
  simp only [List.map_cons, List.map_nil, applyList, Behavior.pair_apply, ht, hf r s hs, ne_self_iff_false] at hne

theorem forwardTest_safe {a : Behavior} (ha : Completion.embed a ≤ Completion.A) (n : Nat) (i : Fin n) :
    SafeTest n (forwardTest a n i) := by
  intro x
  rw [forwardTest, forward_apply]
  apply app_eq_bot_of_embed_le_A ha
  intro r s hs
  rw [callback_apply, feed_apply, project_apply]
  let fs := fields i (app s ⊥)
  let k := fieldSelectorAt n i r
  have h := GenericABind.pack_stack n x k fs [] (by simp [fs, fields])
  change applyList (app (pack n) x) (fs ++ [k]) = applyList (app k x) fs at h
  rw [applyList_append] at h
  change app (applyList (app (pack n) x) fs) k = _ at h
  rw [h, fieldSelectorAt_apply _ _ _ _ _ (by simp [fs, fields]) (app s ⊥) ?_]
  · exact ((Algebra.admissible_iff r s).mp hs ⊥).antisymm _root_.bot_le
  · simp [fs, fields, i.isLt]

def retract (a : Behavior) (n : Nat) : Behavior :=
  retraction n (arityTest n :: List.ofFn (forwardTest a n))

theorem retract_exact {a : Behavior} (ha : Completion.embed a ≤ Completion.A) (n : Nat) :
    Algebra.comp (retract a n) (pack n) = (Algebra.denote .identity : Behavior) := by
  apply retraction_exact
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact arityTest_safe n
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact forwardTest_safe ha n i

private theorem plannedArity_le {n : Nat} {probe : List Behavior} (hk : probe[n]? = some ⊥) :
    Algebra.comp div (stackMap probe) ≤ arityTest n := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hk
  have hlen : (probe.take n).length = n := by simp [Nat.min_eq_left hlt.le]
  obtain ⟨fields, hf⟩ := ReadbackScope.exists_reverse_ofFn (probe.take n) hlen
  have h := List.take_append_drop n probe
  rw [List.drop_eq_getElem_cons hlt, he, ← hf] at h
  rw [← h]
  apply arity_test_le

private theorem completeFields_le {n : Nat} (i : Fin n) {initial : List Behavior} {w : Behavior}
    (hlen : initial.length ≤ n) (hs : initial[i.val]? = some w) :
    List.Forall₂ (· ≤ ·) (completeFields n initial) (fields i w) := by
  apply List.forall₂_iff_get.mpr
  refine ⟨by rw [completeFields_length hlen]; simp [fields], ?_⟩
  intro j h₁ h₂
  change (completeFields n initial)[j] ≤ (fields i w)[j]
  by_cases hj : j = i.val
  · subst j
    have he := (List.getElem?_eq_some_iff.mp (completeFields_slot n initial hs)).2
    rw [he]
    simp [fields, Fin.eta]
  · simp only [fields, List.getElem_ofFn]
    rw [ite_eq_right (fun h => hj (congrArg Fin.val h))]
    exact _root_.le_top

/-- Arity tests are below any retraction family containing the arity test. -/
theorem arityReject_le {R : Nat → Behavior} (harity : ∀ n, arityTest n ≤ R n)
    (n : Nat) (d : Behavior) (hd : GenericABind.ArityTest n d) : d ≤ R n := by
  obtain ⟨probe, hk, rfl⟩ := hd
  exact (plannedArity_le hk).trans (harity _)

private theorem fieldProbe_le_packed [GenericABind.Packing] {R : Nat → Behavior}
    (hfield : ∀ n m (i : Fin n), 0 < m → stackMap (fields i (app (GenericABind.Packing.sec m) ⊥) ++
      GenericABind.Packing.fieldTail n i (R m)) ≤ R n)
    {n m : Nat} (i : Fin n) {d : Behavior} {initial : List Behavior} (hlen : initial.length ≤ n)
    (hm : 0 < m) (hs : initial[i.val]? = some (app (GenericABind.Packing.sec m) ⊥)) (hd : d ≤ R m) :
    stackMap (GenericABind.fieldProbe n i d initial) ≤ R n := by
  refine le_trans ?_ (hfield n m i hm)
  apply Algebra.le_of_app_le
  intro x
  change app (stackMap _) x ≤ app (stackMap _) x
  rw [stackMap_apply, stackMap_apply, GenericABind.fieldProbe]
  exact applyList_mono₂ le_rfl
    (List.rel_append (completeFields_le i hlen hs) (GenericABind.Packing.fieldTail_mono i hd))

/-- Any retraction family containing the decoder, the rejection tests, and
one forwarding test for each field and each inner width, covers the finite
recursive tests. The inner retraction is used as the field discriminator. -/
theorem plannedTest_le_packed [GenericABind.Packing] {R : Nat → Behavior}
    (hreject : ∀ n d, 0 < n → GenericABind.Packing.RejectTest n d → d ≤ R n)
    (hdecode : ∀ n, 0 < n → GenericABind.Packing.decode n ≤ R n)
    (hfield : ∀ n m (i : Fin n), 0 < m → stackMap (fields i (app (GenericABind.Packing.sec m) ⊥) ++
      GenericABind.Packing.fieldTail n i (R m)) ≤ R n)
    {n : Nat} {d : Behavior} (hd : PlannedTest n d) : d ≤ R n := by
  induction hd with
  | reject hn h => exact hreject _ _ hn h
  | field i hlen hm hs _ ih => exact fieldProbe_le_packed hfield i hlen hm hs ih
  | fieldDecode i hlen hm hs => exact fieldProbe_le_packed hfield i hlen hm hs (hdecode _ hm)

theorem planned_retraction_le [GenericABind.Packing] (R : Nat → Behavior)
    (hdecode : ∀ n, 0 < n → GenericABind.Packing.decode n ≤ R n)
    (hreject : ∀ n d, 0 < n → GenericABind.Packing.RejectTest n d → d ≤ R n)
    (hfield : ∀ n m (i : Fin n), 0 < m → stackMap (fields i (app (GenericABind.Packing.sec m) ⊥) ++
      GenericABind.Packing.fieldTail n i (R m)) ≤ R n)
    (n : Nat) (tests : List Behavior) (hn : 0 < n) (hs : ∀ d ∈ tests, PlannedTest n d) :
    GenericABind.Packing.retraction n tests ≤ R n := by
  induction tests with
  | nil => exact hdecode n hn
  | cons d ds ih =>
    change d ⊔ GenericABind.Packing.retraction n ds ≤ R n
    exact sup_le (plannedTest_le_packed hreject hdecode hfield (hs d List.mem_cons_self))
      (ih (fun e he => hs e (List.mem_cons_of_mem _ he)))

theorem A_le_iSup_of_plans [GenericABind.Packing] (R : Nat → Behavior)
    (h : ∀ n tests, 0 < n → (∀ d ∈ tests, PlannedTest n d) →
      GenericABind.Packing.retraction n tests ≤ R n) :
    Completion.A ≤ ⨆ n : {n : Nat // 0 < n},
      Completion.embed (Algebra.pair (R n.1) (GenericABind.Packing.sec n.1)) := by
  rw [Completion.A_eq_sSup_plannedPairs]
  apply sSup_le
  rintro _ ⟨n, tests, hn, hs, rfl⟩
  refine le_trans ?_ (le_iSup (fun n : {n : Nat // 0 < n} =>
    Completion.embed (Algebra.pair (R n.1) (GenericABind.Packing.sec n.1))) ⟨n, hn⟩)
  apply (Completion.embed_le_iff _ _).mpr
  exact pair_mono (h n tests hn hs) le_rfl

/-- A is below the join of one packed pair per positive width, provided
each retraction has the decoder, the packing's rejection tests, and
forwarding tests whose discriminators are the family's own retractions. -/
theorem A_le_iSup_packed [GenericABind.Packing] (R : Nat → Behavior)
    (hdecode : ∀ n, 0 < n → GenericABind.Packing.decode n ≤ R n)
    (hreject : ∀ n d, 0 < n → GenericABind.Packing.RejectTest n d → d ≤ R n)
    (hfield : ∀ n m (i : Fin n), 0 < m → stackMap (fields i (app (GenericABind.Packing.sec m) ⊥) ++
      GenericABind.Packing.fieldTail n i (R m)) ≤ R n) :
    Completion.A ≤ ⨆ n : {n : Nat // 0 < n},
      Completion.embed (Algebra.pair (R n.1) (GenericABind.Packing.sec n.1)) := by
  exact A_le_iSup_of_plans R (planned_retraction_le R hdecode hreject hfield)

/-- A is below every behavior containing, for each positive width, one
pair whose retraction has the decoder, the packing's rejection tests, and
forwarding tests whose discriminators are the family's own retractions. -/
theorem A_le_embed_of_packed [GenericABind.Packing] {a : Behavior} (R : Nat → Behavior)
    (hpair : ∀ n, 0 < n → Algebra.pair (R n) (GenericABind.Packing.sec n) ≤ a)
    (hdecode : ∀ n, 0 < n → GenericABind.Packing.decode n ≤ R n)
    (hreject : ∀ n d, 0 < n → GenericABind.Packing.RejectTest n d → d ≤ R n)
    (hfield : ∀ n m (i : Fin n), 0 < m → stackMap (fields i (app (GenericABind.Packing.sec m) ⊥) ++
      GenericABind.Packing.fieldTail n i (R m)) ≤ R n) :
    Completion.A ≤ Completion.embed a :=
  (A_le_iSup_packed R hdecode hreject hfield).trans
    (iSup_le fun n => (Completion.embed_le_iff _ _).mpr (hpair n.1 n.2))

/-- A is the least behavior containing all its own width instances.
The packed-pair basis reduces the comparison to finite replay tests. -/
theorem A_le_embed_of_widths {a : Behavior}
    (ha : ∀ n, Algebra.pair (retract a n) (pack n) ≤ a) : Completion.A ≤ Completion.embed a := by
  apply A_le_embed_of_packed (retract a) (fun n _ => ha n)
  · intro n _
    rw [GenericABind.flat_decode]
    exact decode_le_retraction _ _
  · exact fun n d _ => arityReject_le (fun n => test_le_retraction List.mem_cons_self) n d
  · intro n m i _
    refine le_trans ?_ (test_le_retraction (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    apply Algebra.le_of_app_le
    intro x
    change app (stackMap (fields i (app (pack m) ⊥) ++ [fieldSelectorAt n i (retract a m)])) x ≤
      app (forwardTest a n i) x
    rw [stackMap_apply, forwardTest, forward_apply, applyList_append]
    have hp := app_mono (ha m) (le_rfl : callback (feed n i) (project n i) x ≤ _)
    rw [Behavior.pair_apply, callback_apply, feed_apply, project_apply] at hp
    exact hp

theorem embed_pair_retract_le_A {a : Behavior} (ha : Completion.embed a ≤ Completion.A)
    (n : Nat) : Completion.embed (Algebra.pair (retract a n) (pack n)) ≤ Completion.A := by
  intro args h
  exact (Completion.mem_A args).mpr ⟨_, _, (retract_exact ha n).le, h⟩

end Hstar.AConstructor
