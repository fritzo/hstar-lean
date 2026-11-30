module

public import Hstar.Polynomial.Casts
public import Hstar.ExactStrictness
import Hstar.A.Applications
import Hstar.ExactArityClashes
import Mathlib.Data.List.OfFn

/-! One raw cast rounds a finite valid polynomial program to constructor joins. -/

@[expose] public section

namespace Hstar

open Observation (Behavior)
open Observation.Behavior

namespace Polynomial

theorem eq_of_applyList_fin (n : Nat) (f g : Behavior)
    (h : ∀ env : Fin n → Behavior, applyList f (List.ofFn env).reverse = applyList g (List.ofFn env).reverse) :
    f = g :=
  le_antisymm (le_of_applyList_fin n f g (fun env => (h env).le))
    (le_of_applyList_fin n g f (fun env => (h env).ge))

private theorem list_denote_top_bound {n : Nat} (bs : List (Bohm n)) (env : Fin n → Behavior) :
    List.Forall₂ (· ≤ ·) (bs.map (Bohm.denote env)) (bs.map (Bohm.denote (fun _ => ⊤))) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih => exact .cons (LambdaKappa.denote_mono_env b.toLambda (fun _ => _root_.le_top)) ih

/-- The finite constructor obtained by replacing payload environments with TOP
bounds the entire source branch before retraction. -/
theorem head_round_upper {m k : Nat} (arity : Fin m → Nat) (i : Fin m)
    (bs : BohmArgs (m + k)) (h : AnswerBound arity (.head (ReadbackScope.old k i) bs))
    (s : Behavior) (env : Fin m → Behavior) (args : Fin k → Behavior) :
    (Bohm.head (ReadbackScope.old k i) bs).denote (ReadbackScope.extend (handlers arity s env) args) ≤
      applyList (app s (applyList
        (app (Algebra.denote (payloadTerm arity i (bs.elems.take (arity i)))) ⊤)
        (List.ofFn env).reverse)) (List.ofFn args).reverse := by
  have hlen := head_argument_count arity i bs h
  rw [payloadTerm_top, Bohm.denote_head_values, ReadbackScope.extend_old, BohmArgs.values_elems]
  have he : bs.elems = bs.elems.take (arity i) ++ bs.elems.drop (arity i) :=
    (List.take_append_drop _ _).symm
  conv_lhs => rw [he, List.map_append, applyList_append]
  rw [show handlers arity s env i = app (post (arity i) s) (env i) from rfl,
    post_apply (arity i) s (env i) _ (by rw [List.length_map, List.length_take]; omega)]
  apply applyList_mono₂
  · exact app_mono le_rfl (applyList_mono₂ le_rfl (list_denote_top_bound _ _))
  · exact head_tail_bound arity i bs h (handlers arity s env) args

private theorem composed_section {k : Nat} (p : PairData) :
    (composePair p (lowerRaiseIter k)).2 = paddedSection k p.2 := by
  apply ext
  intro x
  change app (Algebra.comp (lowerRaiseIter k).2 p.2) x = _
  rw [Observation.Behavior.comp_apply, lowerRaiseIter_section, paddedSection_apply]
  rfl

/-- One exact pair cancels the result section and every finite answer binder.
The payload still contains all correlated uses of that same section. -/
theorem head_payload_transport {m k : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (i : Fin m) (bs : BohmArgs (m + k)) (hlen : bs.elems.length = arity i + k)
    (p : PairData) (he : Algebra.comp p.1 p.2 = Algebra.denote .identity) :
    app (Algebra.denote (payloadTerm arity i (bs.elems.take (arity i)))) p.2 =
      app (cast.transport (composePair p (lowerRaiseIter k)).1 (composePair p (lowerRaiseIter k)).2)
        ((Bohm.head (ReadbackScope.old k i) bs).bindAll.denote Fin.elim0) := by
  apply eq_of_applyList_fin m
  intro env
  rw [payloadTerm_apply, cast.transport_apply, composed_section]
  change _ = app (Algebra.comp p.1 (lowerRaiseIter k).1)
    (applyList ((Bohm.head (ReadbackScope.old k i) bs).bindAll.denote Fin.elim0)
      (List.ofFn (handlers arity (paddedSection k p.2) env)).reverse)
  rw [Observation.Behavior.comp_apply, lowerRaiseIter_apply]
  have hv := denote_bindAll_split (Bohm.head (ReadbackScope.old k i) bs)
    (handlers arity (paddedSection k p.2) env) (fun _ : Fin k => (⊤ : Behavior))
  simp only [List.ofFn_const, List.reverse_replicate] at hv
  rw [hv, Bohm.denote_head_values, ReadbackScope.extend_old, BohmArgs.values_elems]
  have hsplit : bs.elems = bs.elems.take (arity i) ++ bs.elems.drop (arity i) :=
    (List.take_append_drop _ _).symm
  conv_rhs => rw [hsplit, List.map_append, applyList_append]
  rw [show handlers arity (paddedSection k p.2) env i =
      app (post (arity i) (paddedSection k p.2)) (env i) from rfl,
    post_apply (arity i) _ _ _ (by rw [List.length_map, List.length_take]; omega), paddedSection_apply]
  have ht : ((bs.elems.drop (arity i)).map (Bohm.denote
      (ReadbackScope.extend (handlers arity (paddedSection k p.2) env) (fun _ : Fin k => ⊤)))).length = k := by
    rw [List.length_map, List.length_drop, hlen]
    omega
  rw [show applyList (constant k _) _ = _ from raise_iterate_applyList k _ _ ht]
  have hc := congrArg (fun f => app f (applyList (env i)
    ((bs.elems.take (arity i)).map (Bohm.denote
      (ReadbackScope.extend (handlers arity (paddedSection k p.2) env) (fun _ : Fin k => ⊤)))))) he
  simpa only [Observation.Behavior.comp_apply, Observation.Behavior.identity_apply] using hc.symm

/-- Exact-section density replaces every payload use by TOP while retaining
one exact witness for the entire observation. -/
theorem head_round_lower {m k : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (i : Fin m) (bs : BohmArgs (m + k)) (hlen : bs.elems.length = arity i + k) :
    app (Algebra.denote (payloadTerm arity i (bs.elems.take (arity i)))) ⊤ ≤
      app cast.raw ((Bohm.head (ReadbackScope.old k i) bs).bindAll.denote Fin.elim0) := by
  apply le_of_exact_sections
  intro p hp he
  rw [head_payload_transport cast i bs hlen p he]
  exact cast.transport_le (hp.comp (lowerRaiseIter_generated k)).admissible _

/-- A constructor-headed finite program is repaired exactly by replacing all
handler occurrences in its payloads by TOP. Payloads may depend on every
handler; exact-section density retains their shared witness. -/
theorem Cast.head_round_eq {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (i : Fin m) (bs : BohmArgs m) (hlen : bs.elems.length = arity i) :
    app cast.raw ((Bohm.head i bs).bindAll.denote Fin.elim0) =
      app (Algebra.denote (payloadTerm (k := 0) arity i bs.elems)) ⊤ := by
  have hb : AnswerBound (k := 0) arity (.head i bs) := by
    intro z args
    rw [Bohm.denote_head_values, BohmArgs.values_elems]
    simpa only [List.ofFn_zero, List.reverse_nil, applyList, eraseEnv,
      ReadbackScope.extend, constant] using
      (raise_iterate_applyList (arity i) z
        (bs.elems.map (Bohm.denote (eraseEnv arity 0 z args)))
        (by rw [List.length_map, hlen])).le
  have ht : bs.elems.take (arity i) = bs.elems := by
    rw [← hlen, List.take_length]
  apply le_antisymm
  · apply (cast.le_iff _ _).mpr
    intro r s hadm
    apply le_of_applyList_fin m
    intro env
    rw [cast.transport_apply]
    have hu := head_round_upper (k := 0) arity i bs hb s env Fin.elim0
    have hd := denote_bindAll_split (k := 0) (Bohm.head i bs)
      (handlers arity s env) Fin.elim0
    simp only [List.ofFn_zero, List.reverse_nil, applyList, ht] at hu hd
    rw [hd]
    exact (app_mono le_rfl hu).trans ((Algebra.admissible_iff r s).mp hadm _)
  · simpa only [ht, Nat.add_zero, ReadbackScope.old] using
      head_round_lower (k := 0) cast i bs (by simpa using hlen)

/-- Total syntactic repair of a finite normal answer body. Rejected shapes
may return any term: the separate erasure obligation raises them to TOP.
No A, semantic choice, or runtime comparison occurs in this algorithm. -/
def repairBody {m : Nat} (arity : Fin m → Nat) (k : Nat) (b : Bohm (m + k)) : Term :=
  match b with
  | .bot | .top => .bottom
  | .join a b => .app (.app .j (repairBody arity k a)) (repairBody arity k b)
  | .lam b => repairBody arity (k + 1) b
  | .kon b => repairBody arity (k + 1) (b.rename Fin.succ)
  | .head v bs =>
    if hv : k ≤ v.val then
      let i : Fin m := ⟨v.val - k, by have h := v.isLt; omega⟩
      .app (payloadTerm arity i (bs.elems.take (arity i))) .top
    else .bottom
termination_by b.weight
decreasing_by all_goals simp only [Bohm.weight, Bohm.weight_rename]; omega

theorem repairBody_head {m k : Nat} (arity : Fin m → Nat) (i : Fin m)
    (bs : BohmArgs (m + k)) :
    repairBody arity k (.head (ReadbackScope.old k i) bs) =
      .app (payloadTerm arity i (bs.elems.take (arity i))) .top := by
  have hv : (ReadbackScope.old k i).val = k + i.val := by
    clear bs
    induction k with
    | zero => simp only [ReadbackScope.old, Nat.zero_add]
    | succ k ih =>
      change (ReadbackScope.old k i).val + 1 = k + 1 + i.val
      rw [ih]
      omega
  have hk : k ≤ (ReadbackScope.old k i).val := by omega
  simp only [repairBody, hk, ↓reduceDIte]
  have hi : (⟨(ReadbackScope.old k i).val - k, by have h := i.isLt; omega⟩ : Fin m) = i := by
    apply Fin.ext
    simp only [hv, Nat.add_sub_cancel_left]
  simp only [hi]

/-- A finite constructor join covering one finite valid source, with an
explicit syntactic implementation. -/
structure Rounding {m k : Nat} {arity : Fin m → Nat} (cast : Cast arity) (b : Bohm (m + k)) where
  value : Behavior
  natural : Natural arity value
  constructors : ConstructorJoin arity value
  upper : ∀ s env args,
    b.denote (ReadbackScope.extend (handlers arity s env) args) ≤
      applyList (app s (applyList value (List.ofFn env).reverse)) (List.ofFn args).reverse
  lower : value ≤ app cast.raw (b.bindAll.denote Fin.elim0)
  syntax_eq : value = Algebra.denote (repairBody arity k b)

-- The generated injectivity lemma is redundant for simp: all fields but `value` are proofs.
attribute [nolint simpNF] Rounding.mk.injEq

private theorem bindAll_mono {n : Nat} (b c : Bohm n)
    (h : ∀ env, b.denote env ≤ c.denote env) : b.bindAll.denote Fin.elim0 ≤ c.bindAll.denote Fin.elim0 := by
  apply le_of_applyList_fin n
  intro env
  rw [Bohm.denote_bindAll, Bohm.denote_bindAll]
  exact h env

private theorem answerBound_lam {m k : Nat} (arity : Fin m → Nat) (b : Bohm (m + k + 1))
    (h : AnswerBound arity (.lam b)) : AnswerBound (k := k + 1) arity b := by
  intro z args
  have hh := app_mono (h z (fun j => args j.succ)) (le_refl (args 0))
  rw [Bohm.denote_lam_apply] at hh
  simp only [List.ofFn_succ, List.reverse_cons, applyList_append, applyList,
    eraseEnv, ReadbackScope.extend] at hh ⊢
  convert hh using 1

private theorem lam_rename_eq_kon {n : Nat} (b : Bohm n) (env : Fin n → Behavior) :
    (Bohm.lam (b.rename Fin.succ)).denote env = (Bohm.kon b).denote env := by
  apply ext
  intro x
  rw [Bohm.denote_lam_apply, Bohm.denote_rename, Bohm.denote_kon_apply]
  rfl

/-- Rounding is uniform in the constructor signature and answer arity. -/
theorem round_of_answerBound {m : Nat} {arity : Fin m → Nat} (cast : Cast arity)
    (fuel : Nat) : ∀ {k : Nat} (b : Bohm (m + k)), b.weight ≤ fuel → AnswerBound arity b →
      Nonempty (Rounding cast b) := by
  induction fuel with
  | zero => intro k b hw; have hp := b.weight_pos; omega
  | succ fuel ih =>
    intro k b hw hb
    cases b with
    | bot =>
      refine ⟨⟨⊥, Natural.bot arity, .bot, ?_, _root_.bot_le, ?_⟩⟩
      · intro s env args
        rw [Bohm.denote_bot]
        exact _root_.bot_le
      · simp only [repairBody, denote_bottom]
    | top =>
      have hh := hb ⊥ (fun _ => ⊤)
      rw [Bohm.denote_top, applyList_bot] at hh
      exact False.elim (not_le_of_gt bot_lt_top hh)
    | join a b =>
      have ha : AnswerBound arity a := fun z args => le_sup_left.trans (hb z args)
      have hc : AnswerBound arity b := fun z args => le_sup_right.trans (hb z args)
      obtain ⟨ra⟩ := ih a (by change a.weight + b.weight + 1 ≤ fuel + 1 at hw; omega) ha
      obtain ⟨rb⟩ := ih b (by change a.weight + b.weight + 1 ≤ fuel + 1 at hw; omega) hc
      refine ⟨⟨ra.value ⊔ rb.value, ra.natural.sup rb.natural, .sup ra.constructors rb.constructors, ?_, ?_, ?_⟩⟩
      · intro s env args
        rw [Bohm.denote_join, applyList_sup]
        exact sup_le
          ((ra.upper s env args).trans (applyList_mono (app_mono le_rfl le_sup_left) _))
          ((rb.upper s env args).trans (applyList_mono (app_mono le_rfl le_sup_right) _))
      · exact sup_le
          (ra.lower.trans (app_mono le_rfl (bindAll_mono a (.join a b) (fun _ => le_sup_left))))
          (rb.lower.trans (app_mono le_rfl (bindAll_mono b (.join a b) (fun _ => le_sup_right))))
      · rw [repairBody]
        change _ = Algebra.app (Algebra.app (Algebra.denote .j) _) _
        rw [Algebra.j_apply, ra.syntax_eq, rb.syntax_eq]
    | lam b =>
      obtain ⟨r⟩ := ih (k := k + 1) b (by change b.weight + 1 ≤ fuel + 1 at hw; omega)
        (answerBound_lam arity b hb)
      refine ⟨⟨r.value, r.natural, r.constructors, ?_, r.lower, by simpa only [repairBody] using r.syntax_eq⟩⟩
      intro s env args
      apply Algebra.le_of_app_le
      intro x
      change app ((Bohm.lam b).denote _) x ≤ app _ x
      rw [Bohm.denote_lam_apply]
      have hh := r.upper s env (Fin.cases x args)
      simp only [List.ofFn_succ, List.reverse_cons, applyList_append, applyList,
        ReadbackScope.extend, Fin.cases_zero, Fin.cases_succ] at hh
      convert hh using 1
    | kon b =>
      have he : ∀ env, (Bohm.lam (b.rename Fin.succ)).denote env = (Bohm.kon b).denote env :=
        lam_rename_eq_kon b
      have hl : AnswerBound arity (.lam (b.rename Fin.succ)) := fun z args => (he _).le.trans (hb z args)
      obtain ⟨r⟩ := ih (k := k + 1) (b.rename Fin.succ)
        (by rw [Bohm.weight_rename]; change b.weight + 1 ≤ fuel + 1 at hw; omega)
        (answerBound_lam arity _ hl)
      refine ⟨⟨r.value, r.natural, r.constructors, ?_, ?_, by simpa only [repairBody] using r.syntax_eq⟩⟩
      · intro s env args
        apply Algebra.le_of_app_le
        intro x
        change app ((Bohm.kon b).denote _) x ≤ app _ x
        rw [Bohm.denote_kon_apply]
        have hh := r.upper s env (Fin.cases x args)
        simp only [Bohm.denote_rename, List.ofFn_succ, List.reverse_cons, applyList_append,
          applyList, ReadbackScope.extend, Fin.cases_zero, Fin.cases_succ] at hh
        convert hh using 1
      · have hc : (b.rename Fin.succ).bindAll.denote Fin.elim0 = (Bohm.kon b).bindAll.denote Fin.elim0 := by
          apply le_antisymm
          · exact bindAll_mono _ _ (fun env => (he env).le)
          · exact bindAll_mono _ _ (fun env => (he env).ge)
        exact r.lower.trans_eq (congrArg (app cast.raw) hc)
    | head v bs =>
      obtain ⟨i, rfl⟩ := head_is_handler arity v bs hb
      have hlen := head_argument_count arity i bs hb
      refine ⟨⟨app (Algebra.denote (payloadTerm arity i (bs.elems.take (arity i)))) ⊤,
        payloadTerm_natural arity i _ (by rw [List.length_take]; omega),
        .head i ((bs.elems.take (arity i)).map (Bohm.denote (fun _ => ⊤)))
          (by rw [List.length_map, List.length_take]; omega) (payloadTerm_top arity i _),
        head_round_upper arity i bs hb, head_round_lower cast i bs hlen, ?_⟩⟩
      rw [repairBody_head]
      change _ = app (Algebra.denote (payloadTerm arity i (bs.elems.take (arity i))))
        (Algebra.denote .top)
      rw [denote_top]

end Polynomial
end Hstar
