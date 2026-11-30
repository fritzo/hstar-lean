module

public import Hstar.GenericABind.Reducer
import Hstar.GenericABind.AssignedLaws
import Hstar.GenericABind.FullAdequacy
import Hstar.GenericABind.ContextualLaws
import Mathlib.Data.List.Induction

/-! A reusable reducer that finishes at a bare section can only use
substitution-stable head steps on its way there. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Code)

/-- The steps that can lead to a section without opening a scope. -/
inductive BareSection (a : Nat) {n : Nat} : Expr n → List (Expr n) → List (Expr n) → Prop where
  | done (args : List (Expr n)) : BareSection a (.atom (.sec a)) args args
  | app {f x : Expr n} {xs args} : BareSection a f (x :: xs) args → BareSection a (f.app x) xs args
  | codeApp {f x : Code} {xs args} :
      BareSection a (.code f) (.code x :: xs) args → BareSection a (.code (.app f x)) xs args
  | beta {b : Expr (n + 1)} {x : Expr n} {xs args} :
      BareSection a (b.subst (Fin.cases x Expr.var)) xs args → BareSection a b.lam (x :: xs) args
  | cancel {b : Nat} {x : Expr n} {xs args} :
      BareSection a x xs args → BareSection a (.atom (.retract b)) (((Expr.atom (.sec b)).app x) :: xs) args

theorem BareSection.correct {a n : Nat} {t : Expr n} {xs args : List (Expr n)}
    (run : BareSection a t xs args) :
    let lhs := xs.foldl Expr.app t
    let rhs := args.foldl Expr.app (.atom (.sec a))
    Less lhs rhs ∧ Less rhs lhs := by
  induction run with
  | done => exact ⟨Less.refl _, Less.refl _⟩
  | app _ ih => exact ih
  | @codeApp f x _ _ _ ih =>
    have he : Less (.code (n := n) (.app f x)) ((.code f : Expr n).app (.code x)) ∧
        Less ((.code f : Expr n).app (.code x)) (.code (.app f x)) := by
      apply contextual_eq_of_denote assigned_dominance
      intro atoms env
      simp only [Expr.denote_app, Expr.denote_code]
      rfl
    exact ⟨(he.1.foldl_app _).trans ih.1, ih.2.trans (he.2.foldl_app _)⟩
  | @beta b x xs args _ ih =>
    have h := contextual_beta b x
    exact ⟨(h.1.foldl_app xs).trans ih.1, ih.2.trans (h.2.foldl_app xs)⟩
  | @cancel b x xs args _ ih =>
    have h := contextual_cancellation b x
    exact ⟨(h.1.foldl_app xs).trans ih.1, ih.2.trans (h.2.foldl_app xs)⟩

private theorem step_retract {n depth : Nat} (frames : Context depth n) (a : Nat) (x : Expr depth)
    (xs : List (Expr depth)) (h : ∀ b, x ≠ .bind b) :
    (⟨depth, frames, .atom (.retract a), x :: xs⟩ : ReducerState n).step =
      (matchRetraction a x).map fun r =>
        ⟨⟨depth, frames, r.result, xs⟩, (r.forward.foldl_app xs).fill frames,
          (r.backward.foldl_app xs).fill frames⟩ := by
  cases x with
  | bind b => exact (h b rfl).elim
  | _ => rfl

private theorem step_depth_le {n : Nat} (s : ReducerState n) :
    ∀ r : ReducerStep s, s.step = some r → s.depth ≤ r.state.depth := by
  refine ReducerState.step.fun_cases (motive := fun s => ∀ r : ReducerStep s,
    s.step = some r → s.depth ≤ r.state.depth) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s
  · intros
    simp only [ReducerState.step, Option.some.injEq] at *
    subst_vars
    exact le_rfl
  · intros
    simp only [ReducerState.step, Option.some.injEq] at *
    subst_vars
    exact le_rfl
  · intros
    simp only [ReducerState.step, Option.some.injEq] at *
    subst_vars
    exact le_rfl
  · intros
    simp only [ReducerState.step, Option.some.injEq] at *
    subst_vars
    exact Nat.le_succ _
  · intros
    simp only [ReducerState.step, Option.some.injEq] at *
    subst_vars
    exact (Nat.le_succ _).trans (Nat.le_succ _)
  · intros
    simp only [ReducerState.step, Option.some.injEq] at *
    subst_vars
    exact le_rfl
  · intro depth frames a x xs hn r hr
    rw [step_retract frames a x xs hn] at hr
    obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact le_rfl
  · intro s h₁ h₂ h₃ h₄ h₅ h₆ h₇ r hr
    unfold ReducerState.step at hr
    split at hr
    all_goals first
      | contradiction
      | exact (h₁ _ _ _ _ _ rfl).elim
      | exact (h₂ _ _ _ _ _ rfl).elim
      | exact (h₃ _ _ _ _ _ rfl).elim
      | exact (h₄ _ _ _ rfl).elim
      | exact (h₅ _ _ _ _ rfl).elim
      | exact (h₆ _ _ _ _ _ rfl).elim
      | exact (h₇ _ _ _ _ _ rfl).elim

theorem ReducerState.reduce_depth_le {n : Nat} (s : ReducerState n) (fuel : Nat) :
    s.depth ≤ (s.reduce fuel).state.depth := by
  induction fuel generalizing s with
  | zero => exact le_rfl
  | succ fuel ih =>
    unfold ReducerState.reduce
    split
    next => exact le_rfl
    next r eq => exact (step_depth_le s r eq).trans (ih r.state)

private theorem reduce_stops {n fuel : Nat} {s : ReducerState n} (hs : s.step = none) :
    (s.reduce (fuel + 1)).state = s := by
  simp only [ReducerState.reduce, hs]

private theorem reduce_steps {n fuel : Nat} {s : ReducerState n} {r : ReducerStep s}
    (hs : s.step = some r) : (s.reduce (fuel + 1)).state = (r.state.reduce fuel).state := by
  simp only [ReducerState.reduce, hs]

/-- A finished section at the starting depth is accompanied by a
bare-head derivation and exactly the resulting pending spine. -/
theorem ReducerState.reduce_bareSection {n : Nat} (s : ReducerState n) (fuel a : Nat)
    (hdepth : (s.reduce fuel).state.depth = s.depth)
    (hhead : (s.reduce fuel).state.focus = .atom (.sec a)) :
    ∃ args, BareSection a s.focus s.pending args ∧
      (s.reduce fuel).state.readback = s.frames.fill (args.foldl Expr.app (.atom (.sec a))) := by
  induction fuel generalizing s with
  | zero =>
    change s.focus = .atom (.sec a) at hhead
    exact ⟨s.pending, hhead ▸ BareSection.done s.pending, by simp [ReducerState.reduce, readback, hhead]⟩
  | succ fuel ih =>
    revert hdepth hhead
    refine ReducerState.step.fun_cases (motive := fun s =>
      (s.reduce (fuel + 1)).state.depth = s.depth →
      (s.reduce (fuel + 1)).state.focus = .atom (.sec a) →
      ∃ args, BareSection a s.focus s.pending args ∧
        (s.reduce (fuel + 1)).state.readback = s.frames.fill (args.foldl Expr.app (.atom (.sec a))))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s
    · intro depth frames f x xs hdepth hhead
      simp only [ReducerState.reduce, ReducerState.step] at hdepth hhead ⊢
      obtain ⟨args, hr, he⟩ := ih _ hdepth hhead
      exact ⟨args, .app hr, he⟩
    · intro depth frames f x xs _ hdepth hhead
      simp only [ReducerState.reduce, ReducerState.step] at hdepth hhead ⊢
      obtain ⟨args, hr, he⟩ := ih _ hdepth hhead
      exact ⟨args, .codeApp hr, he⟩
    · intro depth frames b x xs _ hdepth hhead
      simp only [ReducerState.reduce, ReducerState.step] at hdepth hhead ⊢
      obtain ⟨args, hr, he⟩ := ih _ hdepth hhead
      exact ⟨args, .beta hr, he⟩
    · intro depth frames b hdepth _
      simp only [ReducerState.reduce, ReducerState.step] at hdepth
      have h := (ReducerState.mk (depth + 1) (frames.comp (.lam .hole)) b []).reduce_depth_le fuel
      rw [hdepth] at h
      change depth + 1 ≤ depth at h
      omega
    · intro depth frames b xs _ hdepth _
      simp only [ReducerState.reduce, ReducerState.step] at hdepth
      have h := (ReducerState.mk (depth + 2) (frames.comp (.bind .hole)) b
        (xs.map (fun x => x.rename (fun i => i.succ.succ)))).reduce_depth_le fuel
      rw [hdepth] at h
      change depth + 2 ≤ depth at h
      omega
    · intro depth frames b body xs _ hdepth hhead
      simp only [ReducerState.reduce, ReducerState.step] at hdepth hhead
      obtain ⟨args, hr, _⟩ := ih _ hdepth hhead
      cases hr
    · intro depth frames b x xs hn hdepth hhead
      cases hm : matchRetraction b x with
      | none =>
        rw [reduce_stops (by rw [step_retract frames b x xs hn, hm]; rfl)] at hhead
        cases hhead
      | some rewrite =>
        let step : ReducerStep (⟨depth, frames, .atom (.retract b), x :: xs⟩ : ReducerState n) :=
          ⟨⟨depth, frames, rewrite.result, xs⟩, (rewrite.forward.foldl_app xs).fill frames,
            (rewrite.backward.foldl_app xs).fill frames⟩
        have hrw : (⟨depth, frames, .atom (.retract b), x :: xs⟩ : ReducerState n).step = some step := by
          rw [step_retract frames b x xs hn, hm]
          rfl
        rw [reduce_steps hrw] at hdepth hhead ⊢
        obtain ⟨args, hr, he⟩ := ih _ hdepth hhead
        rcases matchRetraction_result_cases b x hm with htop | ⟨u, v, hj⟩ | hc
        · change BareSection a rewrite.result xs args at hr
          rw [htop] at hr
          cases hr
        · change BareSection a rewrite.result xs args at hr
          rw [hj] at hr
          cases hr
        · refine ⟨args, ?_, he⟩
          rw [hc]
          exact .cancel hr
    · intro s h₁ h₂ h₃ h₄ h₅ h₆ h₇ hdepth hhead
      have hn : s.step = none := by
        unfold ReducerState.step
        split
        all_goals first
          | rfl
          | exact (h₁ _ _ _ _ _ rfl).elim
          | exact (h₂ _ _ _ _ _ rfl).elim
          | exact (h₃ _ _ _ _ _ rfl).elim
          | exact (h₄ _ _ _ rfl).elim
          | exact (h₅ _ _ _ _ rfl).elim
          | exact (h₆ _ _ _ _ _ rfl).elim
          | exact (h₇ _ _ _ _ _ rfl).elim
      rw [reduce_stops hn] at hhead ⊢
      exact ⟨s.pending, hhead ▸ BareSection.done s.pending, by simp [readback, hhead]⟩

private theorem subst_beta {n m : Nat} (b : Expr (n + 1)) (x : Expr n) (σ : Fin n → Expr m) :
    (b.subst (Fin.cases x Expr.var)).subst σ =
      (b.subst (Expr.liftSub σ)).subst (Fin.cases (x.subst σ) Expr.var) := by
  rw [Expr.subst_after_subst, Expr.subst_after_subst]
  congr 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  change σ j = ((σ j).rename Fin.succ).subst (Fin.cases (x.subst σ) Expr.var)
  rw [Expr.subst_after_rename, show (fun q => Fin.cases (x.subst σ) Expr.var q.succ) = Expr.var from rfl,
    Expr.subst_identity]

private def IsSealing {n m : Nat} (next : Nat) (σ : Fin n → Expr m) : Prop :=
  ∀ i, (∃ j, σ i = .var j) ∨ (∃ a ≥ next, σ i = .testSection a)

private theorem IsSealing.not_atom {n m next : Nat} {σ : Fin n → Expr m} (h : IsSealing next σ)
    (i : Fin n) (name : Atom) : σ i ≠ .atom name := by
  rcases h i with ⟨j, hj⟩ | ⟨a, ha, hj⟩ <;> rw [hj] <;> intro h <;> cases h

private theorem IsSealing.not_code {n m next : Nat} {σ : Fin n → Expr m} (h : IsSealing next σ)
    (i : Fin n) (c : Code) : σ i ≠ .code c := by
  rcases h i with ⟨j, hj⟩ | ⟨a, ha, hj⟩ <;> rw [hj] <;> intro h <;> cases h

private theorem IsSealing.not_lambda {n m next : Nat} {σ : Fin n → Expr m} (h : IsSealing next σ)
    (i : Fin n) (b : Expr (m + 1)) : σ i ≠ .lam b := by
  rcases h i with ⟨j, hj⟩ | ⟨a, ha, hj⟩ <;> rw [hj] <;> intro h <;> cases h

private theorem BareSection.atom_forces_name {a b m : Nat} {xs args : List (Expr m)}
    (run : BareSection a (.atom (.sec b)) xs args) : a = b := by
  cases run
  rfl

private theorem subst_atom_inv {n m next : Nat} {σ : Fin n → Expr m} {t : Expr n} {a : Atom}
    (hσ : IsSealing next σ) (he : t.subst σ = .atom a) : t = .atom a := by
  cases t with
  | var i => exact (hσ.not_atom i a he).elim
  | atom b => exact Expr.atom.inj he ▸ rfl
  | _ => cases he

private theorem subst_section_inv {n m next b : Nat} {σ : Fin n → Expr m} {t : Expr n} {x : Expr m}
    (hσ : IsSealing next σ) (hb : b < next)
    (he : t.subst σ = (.atom (.sec b) : Expr m).app x) :
    ∃ p : Expr n, t = (Expr.atom (.sec b)).app p ∧ p.subst σ = x := by
  cases t with
  | var i =>
    rcases hσ i with ⟨j, hj⟩ | ⟨a, ha, hj⟩
    · change σ i = _ at he
      rw [hj] at he
      cases he
    · change σ i = _ at he
      rw [hj] at he
      have e : a = b := Atom.sec.inj (Expr.atom.inj (Expr.app.inj he).1)
      omega
  | app f p =>
    have hfun := subst_atom_inv hσ (Expr.app.inj he).1
    subst f
    exact ⟨p, rfl, (Expr.app.inj he).2⟩
  | _ => cases he

private theorem BareSection.unseal {a m next : Nat} {u : Expr m} {ys args : List (Expr m)}
    (run : BareSection a u ys args) (ha : a < next) :
    ∀ {n : Nat} (t : Expr n) (xs : List (Expr n)) (σ : Fin n → Expr m),
      IsSealing next σ → LiveAt next t → (∀ x ∈ xs, LiveAt next x) →
      t.subst σ = u → xs.map (Expr.subst σ) = ys →
      ∃ original, BareSection a t xs original ∧ original.map (Expr.subst σ) = args := by
  induction run with
  | done args =>
    intro n t xs σ hσ _ _ he hx
    have e := subst_atom_inv hσ he
    subst t
    exact ⟨xs, .done _, hx⟩
  | @app f x ys args run ih =>
    intro n t xs σ hσ ht hl he hx
    cases t with
    | var i =>
      change σ i = f.app x at he
      rcases hσ i with ⟨j, hj⟩ | ⟨b, hb, hj⟩
      · rw [hj] at he
        cases he
      · rw [hj] at he
        have hf : f = .atom (.sec b) := (Expr.app.inj he).1.symm
        subst f
        have e := run.atom_forces_name
        omega
    | app f₀ x₀ =>
      cases ht with
      | app hf ha =>
        obtain ⟨args, hr, hr'⟩ := ih f₀ (x₀ :: xs) σ hσ hf
          (fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ ha) (hl p))
          (Expr.app.inj he).1 (by simpa only [List.map_cons, hx] using congrArg (· :: ys) (Expr.app.inj he).2)
        exact ⟨args, .app hr, hr'⟩
    | _ => cases he
  | @codeApp f x _ _ _ ih =>
    intro n t xs σ hσ _ hl he hx
    cases t with
    | var i => exact (hσ.not_code i (.app f x) he).elim
    | code c =>
      have hcode : c = .app f x := Expr.code.inj he
      subst c
      obtain ⟨args, hr, he⟩ := ih (.code f) (.code x :: xs) σ hσ (.code f)
        (fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ LiveAt.code x) (hl p))
        rfl (by rw [List.map_cons, hx]; rfl)
      exact ⟨args, .codeApp hr, he⟩
    | _ => cases he
  | @beta b x ys args run ih =>
    intro n t xs σ hσ ht hl he hx
    cases t with
    | var i => exact (hσ.not_lambda i b he).elim
    | lam b₀ =>
      cases xs with
      | nil => cases hx
      | cons x₀ xs =>
        obtain ⟨ex, exs⟩ := List.cons.inj hx
        have eb : b₀.subst (Expr.liftSub σ) = b := Expr.lam.inj he
        have hlive : LiveAt next (b₀.subst (Fin.cases x₀ Expr.var)) := by
          cases ht with
          | lam hb => exact hb.subst _ (fun i => Fin.cases (hl x₀ (by simp)) (fun j => .var j) i)
        obtain ⟨args, hr, he⟩ := ih (b₀.subst (Fin.cases x₀ Expr.var)) xs σ hσ hlive
          (fun p hp => hl p (List.mem_cons_of_mem _ hp))
          (by rw [subst_beta, eb, ex]) exs
        exact ⟨args, .beta hr, he⟩
    | _ => cases he
  | @cancel b x ys args run ih =>
    intro n t xs σ hσ ht hl he hx
    have eq := subst_atom_inv hσ he
    subst t
    cases xs with
    | nil => cases hx
    | cons x₀ xs =>
      obtain ⟨ex, exs⟩ := List.cons.inj hx
      cases ht with
      | atom _ hb =>
        obtain ⟨p, rfl, hp⟩ := subst_section_inv hσ hb ex
        have hlive := hl ((Expr.atom (.sec b)).app p) List.mem_cons_self
        cases hlive with
        | app _ hpLive =>
          obtain ⟨args, hr, he⟩ := ih p xs σ hσ hpLive (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hp exs
          exact ⟨args, .cancel hr, he⟩

private theorem Less.lamMany_bind {n k : Nat} {x y : Expr (n + k)} (h : Less x y) :
    Less (x.lamMany k) (y.lamMany k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.lam

/-- When the reusable reducer reaches the intended section with no
remaining scope frames, its sealed payload and fields are exactly the
instances of one unsealed spine. Binding the fresh pairs gives the
contextual result of retracting the original lambda operand. -/
theorem contextual_retract_of_sealed_reduction {n k : Nat} (a next fuel : Nat) (ha : a < next)
    (body : Expr (n + k)) (live : LiveAt next body) (names : Fin k ↪ Nat) (fresh : ∀ i, next ≤ names i)
    (payload : Expr n) (fields : Fin k → Expr n)
    (hdepth : ((ReducerState.start (body.subst
      (ReadbackScope.extend Expr.var (fun i => Expr.testSection (names i))))).reduce fuel).state.depth = n)
    (hhead : ((ReducerState.start (body.subst
      (ReadbackScope.extend Expr.var (fun i => Expr.testSection (names i))))).reduce fuel).state.focus =
        .atom (.sec a))
    (hargs : ((ReducerState.start (body.subst
      (ReadbackScope.extend Expr.var (fun i => Expr.testSection (names i))))).reduce fuel).state.readback =
        ((List.ofFn fields).reverse.foldl Expr.app ((Expr.atom (.sec a)).app payload))) :
    ∃ original : Expr (n + k), ∃ originalFields : Fin k → Expr (n + k),
      let σ := ReadbackScope.extend Expr.var (fun i => Expr.testSection (names i))
      let source := (Expr.atom (.retract a)).app (body.lamMany k)
      let result := sealedSpineResult original originalFields
      original.subst σ = payload ∧ (∀ i, (originalFields i).subst σ = fields i) ∧
        Less source result ∧ Less result source := by
  classical
  let σ : Fin (n + k) → Expr n := ReadbackScope.extend Expr.var (fun i => Expr.testSection (names i))
  have hσ : IsSealing next σ := by
    intro i
    exact ReadbackScope.extend_rel (fun (x : Expr n) (_ : Expr n) =>
      (∃ j, x = .var j) ∨ ∃ a ≥ next, x = .testSection a)
      (env := Expr.var) (args := fun j => Expr.testSection (names j))
      (target := Expr.var) (rest := fun j => Expr.testSection (names j))
      (fun j => Or.inl ⟨j, rfl⟩) (fun j => Or.inr ⟨names j, fresh j, rfl⟩) i
  obtain ⟨args, hr, he⟩ := (ReducerState.start (body.subst σ)).reduce_bareSection fuel a hdepth hhead
  obtain ⟨original, horig, himage⟩ := hr.unseal ha body [] σ hσ live (by simp) rfl rfl
  have argsEq : args = payload :: (List.ofFn fields).reverse := by
    have hread : args.foldl Expr.app (.atom (.sec a) : Expr n) =
        (payload :: (List.ofFn fields).reverse).foldl Expr.app (.atom (.sec a)) :=
      he.symm.trans hargs
    have unfoldStack (l : List (Expr n)) :
        (splitApps (l.foldl Expr.app (.atom (.sec a))) []).val.2 = l := by
      suffices ∀ more : List (Expr n), (splitApps (l.foldl Expr.app (.atom (.sec a))) more).val.2 = l ++ more by
        simpa only [List.append_nil] using this []
      induction l using List.reverseRecOn with
      | nil => intro more; rfl
      | append_singleton l x ih =>
        intro more
        rw [List.foldl_append]
        change (splitApps (l.foldl Expr.app (.atom (.sec a))) (x :: more)).val.2 = _
        rw [ih, List.append_assoc]
        rfl
    rw [← unfoldStack args, hread, unfoldStack]
  rw [argsEq] at himage
  cases original with
  | nil => cases himage
  | cons x xs =>
    obtain ⟨hx, hs⟩ := List.cons.inj himage
    have hlen : xs.length = k := by
      have e := congrArg List.length hs
      change (xs.map (Expr.subst σ)).length = (List.ofFn fields).reverse.length at e
      simpa only [List.length_map, List.length_reverse, List.length_ofFn] using e
    let fields₀ (i : Fin k) : Expr (n + k) := xs.reverse[i.val]'(by simp [hlen])
    have hf (i : Fin k) : (fields₀ i).subst σ = fields i := by
      have hreverse := congrArg List.reverse hs
      change (xs.map (Expr.subst σ)).reverse = (List.ofFn fields).reverse.reverse at hreverse
      simp only [List.reverse_reverse, ← List.map_reverse] at hreverse
      have hget := List.getElem?_eq_getElem (l := xs.reverse) (i := i.val) (by simp [hlen])
      exact Option.some.inj (by
        have e := congrArg (fun l : List (Expr n) => l[i.val]?) hreverse
        change (xs.reverse.map (Expr.subst σ))[i.val]? = (List.ofFn fields)[i.val]? at e
        simpa only [fields₀, List.getElem?_map, List.getElem?_ofFn, i.isLt, dite_true, hget,
          Option.map_some] using e)
    have hspine := contextual_retract_sealedSpine a x fields₀
    have hp := horig.correct
    simp only [List.foldl_nil, List.foldl_cons] at hp
    have hrw : (xs.foldl Expr.app ((Expr.atom (.sec a)).app x)).lamMany k = sectionSpine a x fields₀ := by
      rw [sectionSpine, reverse_tuple xs hlen]
    have h₁ := hp.1.lamMany_bind (k := k)
    have h₂ := hp.2.lamMany_bind (k := k)
    rw [hrw] at h₁ h₂
    exact ⟨x, fields₀, hx, hf, ((Less.refl _).app h₁).trans hspine.1,
      hspine.2.trans ((Less.refl _).app h₂)⟩

end Hstar.GenericABind
