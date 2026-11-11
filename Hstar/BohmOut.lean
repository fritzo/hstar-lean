module

public import Hstar.GenericHeadTests
public import Hstar.BohmRigidity
import Hstar.HeadReadback
import Mathlib.Data.List.OfFn

/-!
# Finite Böhm-out for a free variable of a join-free readback

Every other variable is supplied a Church tuple operator of one common
width. Each step pads that head's arguments to the chosen width and selects
the child on the path. The last head is the free variable, with a stack of
fixed length independent of its value.
-/

@[expose] public section

namespace Hstar.Observation

open Behavior

private def tupleProbe (n : Nat) : Behavior :=
  Algebra.denote (((List.ofFn (fun j : Fin n => Expr.var j.succ)).reverse.foldl
    Expr.app (.var 0)).abstractAll)

private theorem tupleProbe_apply {n : Nat} (fields : List Behavior) (hn : fields.length = n)
    (select : Behavior) :
    applyList (tupleProbe n) (fields ++ [select]) = applyList select fields := by
  obtain ⟨args, ha⟩ := ReadbackScope.exists_reverse_ofFn fields hn
  have he := Expr.abstractAll_apply
    ((List.ofFn (fun j : Fin n => Expr.var j.succ)).reverse.foldl Expr.app (.var 0))
    (Fin.cases select args)
  rw [List.ofFn_succ, List.reverse_cons] at he
  simp only [Fin.cases_zero, Fin.cases_succ, ha] at he
  rw [Expr.eval_foldl_app] at he
  simpa only [tupleProbe, Algebra.eval, Fin.cases_zero, Fin.cases_succ, List.map_reverse,
    List.map_ofFn, Function.comp_def, ha] using he

private def selector {n : Nat} (i : Fin n) : Behavior :=
  Algebra.denote ((Expr.var i.rev : Expr (Fin n)).abstractAll)

private theorem selector_apply {n : Nat} (i : Fin n) (fields : List Behavior)
    (hn : fields.length = n) :
    applyList (selector i) fields = fields[i.val]'(by omega) := by
  obtain ⟨args, rfl⟩ := ReadbackScope.exists_reverse_ofFn fields hn
  rw [selector, Expr.abstractAll_apply, Algebra.eval, List.getElem_reverse, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp [Fin.val_rev]
  omega

private theorem readback_bind_avoids {m : Nat} (k : Nat) (t : Bohm (m + k)) (v : Fin m) :
    (Bohm.bindMany k t).avoids v = t.avoids (ReadbackScope.old k v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Bohm.bindMany, ih]; rfl

private theorem readback_join_avoids {m : Nat} (ts : List (Bohm m)) (v : Fin m) :
    (Bohm.joinMany ts).avoids v = true ↔ ∀ t ∈ ts, t.avoids v = true := by
  induction ts with
  | nil => simp [Bohm.joinMany, Bohm.avoids]
  | cons t ts ih =>
    change ((t.avoids v && (Bohm.joinMany ts).avoids v) = true) ↔ _
    rw [Bool.and_eq_true_iff, ih, List.forall_mem_cons]

private theorem readback_args_avoids {m : Nat} (ts : List (Bohm m)) (v : Fin m) :
    (BohmArgs.ofList ts).avoids v = true ↔ ∀ t ∈ ts, t.avoids v = true := by
  induction ts with
  | nil => simp [BohmArgs.ofList, BohmArgs.avoids]
  | cons t ts ih =>
    change ((t.avoids v && (BohmArgs.ofList ts).avoids v) = true) ↔ _
    rw [Bool.and_eq_true_iff, ih, List.forall_mem_cons]

private theorem joinFree_rename {α β : Type} (t : HeadExpr α) (f : α → β) :
    (t.rename f).joinFree = t.joinFree := by
  induction t with
  | var | const => rfl
  | app f x ihf ihx => exact congrArg₂ (· && ·) ihf ihx

private def resultArgs {α : Type} : HeadResult α → List (HeadExpr α)
  | .top => []
  | .var _ args => args

private theorem HeadExposure.result_joinFree {α : Type} {t : HeadExpr α}
    {args : List (HeadExpr α)} {result : HeadResult α}
    (h : HeadExposure t args result) (ht : t.joinFree = true)
    (ha : ∀ x ∈ args, x.joinFree = true) :
    ∀ x ∈ resultArgs result, x.joinFree = true := by
  induction h with
  | top => simp [resultArgs]
  | var => exact ha
  | app _ ih =>
    simp only [HeadExpr.joinFree, Bool.and_eq_true_iff] at ht
    exact ih ht.1 (List.forall_mem_cons.mpr ⟨ht.2, ha⟩)
  | constApp _ ih =>
    simp only [HeadExpr.joinFree, Code.joinFree, Bool.and_eq_true_iff] at ht
    exact ih ht.1 (List.forall_mem_cons.mpr ⟨ht.2, ha⟩)
  | s _ ih =>
    simp only [HeadExpr.joinFree, Bool.and_eq_true_iff, List.forall_mem_cons] at ih ha
    exact ih ⟨⟨ha.1, ha.2.2.1⟩, ha.2.1, ha.2.2.1⟩ ha.2.2.2
  | k _ ih =>
    simp only [List.forall_mem_cons] at ha
    exact ih ha.1 ha.2.2
  | i _ ih =>
    simp only [List.forall_mem_cons] at ha
    exact ih ha.1 ha.2
  | b _ ih =>
    simp only [HeadExpr.joinFree, Bool.and_eq_true_iff, List.forall_mem_cons] at ih ha
    exact ih ⟨ha.1, ha.2.1, ha.2.2.1⟩ ha.2.2.2
  | w _ ih =>
    simp only [HeadExpr.joinFree, Bool.and_eq_true_iff, List.forall_mem_cons] at ih ha
    exact ih ⟨⟨ha.1, ha.2.1⟩, ha.2.1⟩ ha.2.2
  | jLeft | jRight => cases ht

private theorem readbackVars_joinFree (m q : Nat) :
    ∀ x ∈ readbackVars m q, x.joinFree = true := by
  intro x hx
  rw [readbackVars, List.mem_reverse, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  rfl

private theorem extend_except {m q : Nat} (v : Fin m) (env : Fin m → Behavior) (p : Behavior)
    (h : ∀ i, i ≠ v → env i = p) :
    ∀ i, i ≠ ReadbackScope.old q v → ReadbackScope.extend env (fun _ : Fin q => p) i = p := by
  induction q with
  | zero => exact h
  | succ q ih =>
    intro i
    exact Fin.cases (fun _ => rfl) (fun j hj => ih j (fun he => hj (congrArg Fin.succ he))) i

private def Exposable {m : Nat} (v : Fin m) (t : HeadExpr (Fin m)) : Prop :=
  ∃ arity bound : Nat, ∀ width, bound ≤ width →
    ∃ out : List Behavior, ∀ env : Fin m → Behavior,
      (∀ i, i ≠ v → env i = tupleProbe width) →
      ∃ args : List Behavior, args.length = arity ∧
        applyList (t.eval env) out = applyList (env v) args

private theorem expose_layer {m : Nat} (t : HeadExpr (Fin m)) (v : Fin m) (q : Nat)
    {head : Fin (m + q)} {args : List (HeadExpr (Fin (m + q)))}
    (h : HeadExposure (t.rename (ReadbackScope.old q)) (readbackVars m q) (.var head args))
    (ht : t.joinFree = true)
    (hpath : head = ReadbackScope.old q v ∨
      ∃ child ∈ args, Exposable (ReadbackScope.old q v) child) : Exposable v t := by
  have he (width : Nat) (env : Fin m → Behavior) :
      applyList (t.eval env) (List.replicate q (tupleProbe width)) =
        applyList (ReadbackScope.extend env (fun _ : Fin q => tupleProbe width) head)
          (args.map (HeadExpr.eval (ReadbackScope.extend env (fun _ : Fin q => tupleProbe width)))) := by
    let target := ReadbackScope.extend env (fun _ : Fin q => tupleProbe width)
    have he := h.exact_of_joinFree ((joinFree_rename t _).trans ht) (readbackVars_joinFree m q) target
    rw [HeadExpr.evalStack, readbackVars_eval, HeadExpr.eval_rename] at he
    simpa only [target, ReadbackScope.extend_old, List.ofFn_const, List.reverse_replicate,
      HeadResult.eval, HeadExpr.evalStack, HeadExpr.eval] using he.symm
  by_cases hh : head = ReadbackScope.old q v
  · refine ⟨args.length, 0, fun width _ => ⟨List.replicate q (tupleProbe width), ?_⟩⟩
    intro env _
    refine ⟨args.map (HeadExpr.eval (ReadbackScope.extend env (fun _ : Fin q => tupleProbe width))),
      by simp, ?_⟩
    rw [he, hh, ReadbackScope.extend_old]
  · obtain ⟨child, hc, arity, bound, hchild⟩ := hpath.resolve_left hh
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hc
    refine ⟨arity, max bound args.length, fun width hw => ?_⟩
    have hb : bound ≤ width := (le_max_left _ _).trans hw
    have hlen : args.length ≤ width := (le_max_right _ _).trans hw
    let fill := List.replicate (width - args.length) (⊥ : Behavior)
    let choose := selector (⟨i, hi.trans_le hlen⟩ : Fin width)
    obtain ⟨out, hout⟩ := hchild width hb
    refine ⟨List.replicate q (tupleProbe width) ++ (fill ++ [choose]) ++ out, ?_⟩
    intro env henv
    let target := ReadbackScope.extend env (fun _ : Fin q => tupleProbe width)
    have hz := extend_except (q := q) v env (tupleProbe width) henv
    obtain ⟨ys, hys, ho⟩ := hout target hz
    have hproject : applyList (applyList (tupleProbe width)
        (args.map (HeadExpr.eval target))) (fill ++ [choose]) = child.eval target := by
      rw [← applyList_append, ← List.append_assoc]
      have hl : (args.map (HeadExpr.eval target) ++ fill).length = width := by
        simp only [List.length_append, List.length_map, fill, List.length_replicate]
        omega
      rw [tupleProbe_apply _ hl]
      dsimp only [choose]
      rw [selector_apply _ _ hl, List.getElem_append_left, List.getElem_map, hget]
      simpa only [List.length_map] using hi
    refine ⟨ys, hys, ?_⟩
    rw [applyList_append, applyList_append, he, hz head hh, hproject, ho]
    exact congrArg (fun y => applyList y ys) (ReadbackScope.extend_old env _ v)

private theorem readback_exposable {m : Nat} (fuel : Nat) (t : HeadExpr (Fin m)) (v : Fin m)
    (ht : t.joinFree = true) (hn : (normalReadback fuel t).avoids v ≠ true) :
    Exposable v t := by
  induction fuel generalizing m with
  | zero => exact False.elim (hn rfl)
  | succ fuel ih =>
    have layer (t : HeadExpr (Fin m))
        (ht : t.joinFree = true)
        (hl : (readbackLayer (fuel + 1) (normalReadback fuel) t).avoids v ≠ true) :
        Exposable v t := by
      let q := 3 * (fuel + 1)
      simp only [readbackLayer, readback_bind_avoids, Ne, readback_join_avoids] at hl
      push Not at hl
      obtain ⟨b, hm, hb⟩ := hl
      obtain ⟨result, hr, rfl⟩ := List.mem_map.mp hm
      cases result with
      | top => exact False.elim (hb rfl)
      | var head args =>
        have he := headExplore.sound (fuel + 1) _ _ (.var head args) hr
        apply expose_layer t v q he ht
        by_cases hh : head = ReadbackScope.old q v
        · exact Or.inl hh
        · right
          have hargs : ¬ ∀ child ∈ args,
              (normalReadback fuel child).avoids (ReadbackScope.old q v) = true := by
            intro h
            apply hb
            apply Bool.and_eq_true_iff.mpr
            refine ⟨decide_eq_true hh, (readback_args_avoids _ _).mpr ?_⟩
            intro b hb
            obtain ⟨child, hc, rfl⟩ := List.mem_map.mp hb
            exact h child hc
          push Not at hargs
          obtain ⟨child, hc, hchild⟩ := hargs
          have hp := he.result_joinFree ((joinFree_rename t _).trans ht) (readbackVars_joinFree m q)
          exact ⟨child, hc, ih child _ (hp child hc) hchild⟩
    cases t with
    | var i =>
      have he : i = v := by
        by_contra hi
        exact hn (by simp [normalReadback, Bohm.avoids, BohmArgs.avoids, hi])
      subst i
      exact ⟨0, 0, fun _ _ => ⟨[], fun _ _ => ⟨[], rfl, rfl⟩⟩⟩
    | const c =>
      by_cases hh : (normalReadback fuel (.const c : HeadExpr (Fin m))).avoids v = true
      · apply layer (.const c) ht
        intro ha
        exact hn (Bool.and_eq_true_iff.mpr ⟨hh, ha⟩)
      · exact ih (.const c) v ht hh
    | app f x =>
      by_cases hh : (normalReadback fuel (.app f x)).avoids v = true
      · apply layer (.app f x) ht
        intro ha
        exact hn (Bool.and_eq_true_iff.mpr ⟨hh, ha⟩)
      · exact ih (.app f x) v ht hh

/-- A readback mentioning its free variable gives a fixed observation spine
which extracts that variable applied to a stack of one fixed length. -/
theorem bohm_out_of_readback {t : HeadExpr (Fin 1)} (ht : t.joinFree = true)
    (h : ∃ n, (normalReadback n t).avoids 0 ≠ true) :
    ∃ (out : List Behavior) (arity : Nat), ∀ x,
      ∃ args : List Behavior, args.length = arity ∧
        applyList (t.eval (fun _ => x)) out = applyList x args := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨arity, bound, he⟩ := readback_exposable n t 0 ht hn
  obtain ⟨out, ho⟩ := he bound le_rfl
  exact ⟨out, arity, fun x => ho (fun _ => x) (fun i hi => False.elim (hi (Subsingleton.elim i 0)))⟩

end Hstar.Observation
