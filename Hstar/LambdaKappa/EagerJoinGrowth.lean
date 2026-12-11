module

public import Hstar.LambdaKappa.EagerConstructors

/-!
# Atoms-only growth from distributing constant binders

An atomic substitution can expose a join under many constant binders.
The resulting binary join has a separate copy of each binder in each
branch. Branches can use distinct free heads.
-/

@[expose] public section

namespace Hstar.LambdaKappa

variable {copy : {n : Nat} → LambdaKappa n → Bool}

private def wrapKon {n : Nat} (d : Nat) (a : LambdaKappa n) : LambdaKappa n :=
  match d with
  | 0 => a
  | d + 1 => .kon (wrapKon d a)

private def branches {n : Nat} (leaf : Fin n → LambdaKappa n)
    (last : Fin n) : List (Fin n) → LambdaKappa n
  | [] => leaf last
  | v :: vs => .join (leaf v) (branches leaf last vs)

private def outputBranch {n : Nat} (d : Nat) (v : Fin n) : LambdaKappa n :=
  wrapKon d (.app (.var v) .top)

private theorem eagerKon_wrap_branch {n : Nat} (d : Nat) (v : Fin n) :
    eagerKon (outputBranch d v) = outputBranch (d + 1) v := by
  cases d <;> rfl

private theorem joinConstants_var_branches {n : Nat} (v u : Fin n) (vs : List (Fin n)) :
    joinConstants (.var v) (branches .var u vs) = .join (.var v) (branches .var u vs) := by
  cases vs <;> rfl

private theorem joinConstants_output_branches {n : Nat} (d : Nat) (v u : Fin n)
    (vs : List (Fin n)) :
    joinConstants (outputBranch d v) (branches (outputBranch d) u vs) =
      .join (outputBranch d v) (branches (outputBranch d) u vs) := by
  cases d <;> cases vs <;> rfl

private theorem eagerKon_branches {n : Nat} (d : Nat) (v : Fin n) (vs : List (Fin n)) :
    eagerKon (branches (outputBranch d) v vs) = branches (outputBranch (d + 1)) v vs := by
  induction vs with
  | nil => exact eagerKon_wrap_branch d v
  | cons w ws ih =>
    rw [branches, branches, eagerKon, eagerKon_wrap_branch, ih, joinConstants_output_branches]

private theorem build_branches {n : Nat} (v : Fin n) (vs : List (Fin n)) :
    EagerBuild copy (branches .var v vs) (branches .var v vs) := by
  induction vs with
  | nil => exact .var v
  | cons w ws ih =>
    have h := EagerBuild.join (.var w) ih
    rw [joinConstants_var_branches w v ws] at h
    exact h

private theorem build_app_branches (htop : ∀ n, copy (.top : LambdaKappa n) = true)
    {n : Nat} (v : Fin n) (vs : List (Fin n))
    {a : LambdaKappa n} (ha : EagerBuild copy a .top) :
    EagerBuild copy (.app (branches .var v vs) a) (branches (outputBranch 0) v vs) := by
  induction vs generalizing a with
  | nil => exact .appKeep (.var v) ha rfl
  | cons w ws ih =>
    have hj := build_branches (copy := copy) v (w :: ws)
    have he : eagerAppRoot copy (.join (.var w) (branches .var v ws)) .top =
        some ⟨_, .appJoin (.inl (htop n))⟩ := by
      simp [eagerAppRoot, htop]
    refine .appStep hj ha he ?_
    have h := EagerBuild.join (.appKeep (.var w) .top rfl) (ih EagerBuild.top)
    change EagerBuild copy _ (joinConstants (outputBranch 0 w) _) at h
    rw [joinConstants_output_branches 0 w v ws] at h
    exact h

private def delta {n : Nat} : LambdaKappa n := .lam (.app (.var 0) (.var 0))

private def sourceBody {n : Nat} (d : Nat) (v : Fin n) (vs : List (Fin n)) :
    LambdaKappa (n + 1) :=
  wrapKon d (.app (branches .var v.succ (vs.map Fin.succ)) (.app (.var 0) delta))

private def openedBody {n : Nat} (d : Nat) (v : Fin n) (vs : List (Fin n)) :
    LambdaKappa n :=
  wrapKon d (.app (branches .var v vs) (.app .top delta))

private theorem subst_branches {n : Nat} (v : Fin n) (vs : List (Fin n)) :
    (branches .var v.succ (vs.map Fin.succ)).substZero .top = branches .var v vs := by
  induction vs with
  | nil => rfl
  | cons w ws ih =>
    change LambdaKappa.join (.var w) ((branches .var v.succ (ws.map Fin.succ)).substZero .top) = _
    rw [ih]
    rfl

private theorem subst_sourceBody {n : Nat} (d : Nat) (v : Fin n) (vs : List (Fin n)) :
    (sourceBody d v vs).substZero .top = openedBody d v vs := by
  induction d with
  | zero =>
    change LambdaKappa.app ((branches .var v.succ (vs.map Fin.succ)).substZero .top)
      (.app .top delta) = _
    rw [subst_branches]
    rfl
  | succ d ih => exact congrArg LambdaKappa.kon ih

private theorem build_delta (n : Nat) : EagerBuild copy (delta : LambdaKappa n) delta := by
  have h : eagerLam (.app (.var 0) (.var 0) : LambdaKappa (n + 1)) = delta := by
    rw [eagerLam.eq_def]
    simp [varCount, delta]
  conv_rhs => rw [← h]
  exact .lam (.appKeep (.var 0) (.var 0) rfl)

private theorem build_openedBody (htop : ∀ n, copy (.top : LambdaKappa n) = true)
    {n : Nat} (d : Nat) (v : Fin n) (vs : List (Fin n)) :
    EagerBuild copy (openedBody d v vs) (branches (outputBranch d) v vs) := by
  induction d with
  | zero =>
    have h : EagerBuild copy (.app .top (delta : LambdaKappa n)) .top :=
      .appStep .top (build_delta n) rfl .top
    exact build_app_branches htop v vs h
  | succ d ih =>
    rw [← eagerKon_branches d v vs]
    exact .kon ih

private theorem count_branches_succ {n : Nat} (v : Fin n) (vs : List (Fin n)) :
    varCount 0 (branches .var v.succ (vs.map Fin.succ)) = 0 := by
  induction vs with
  | nil => simp [branches, varCount, Ne.symm (Fin.succ_ne_zero v)]
  | cons w ws ih =>
    change varCount 0 (.var w.succ) + varCount 0 (branches .var v.succ (ws.map Fin.succ)) = 0
    simp [ih, varCount, Ne.symm (Fin.succ_ne_zero w)]

private theorem count_sourceBody {n : Nat} (d : Nat) (v : Fin n) (vs : List (Fin n)) :
    varCount 0 (sourceBody d v vs) = 1 := by
  induction d with
  | zero =>
    change varCount 0 (branches .var v.succ (vs.map Fin.succ)) + 1 = 1
    rw [count_branches_succ]
  | succ d ih => exact ih

private theorem isConst_branches {n : Nat} (v : Fin n) (vs : List (Fin n)) :
    isConst (branches .var v vs) = false := by
  cases vs <;> rfl

private theorem build_sourceBody
    (hcopy : ∀ {n} (t : LambdaKappa n), copy t = true → IsAffine t)
    {n : Nat} (d : Nat) (v : Fin n) (vs : List (Fin n)) :
    EagerBuild copy (sourceBody d v vs) (sourceBody d v vs) := by
  induction d with
  | zero =>
    have hx : EagerBuild copy (.app (.var 0) (delta : LambdaKappa (n + 1)))
        (.app (.var 0) delta) :=
      .appKeep (.var 0) (build_delta _) rfl
    refine .appKeep (build_branches v.succ (vs.map Fin.succ)) hx ?_
    cases vs with
    | nil => rfl
    | cons w ws =>
      change eagerAppRoot copy (.join (.var w.succ) (branches .var v.succ (ws.map Fin.succ)))
        (.app (.var 0) delta) = none
      have hblocked : copy (.app (.var 0) (delta : LambdaKappa (n + 1))) = false := by
        by_cases h : copy (.app (.var 0) (delta : LambdaKappa (n + 1))) = true
        · have hh := (hcopy _ h).2.1
          have hv := IsAffine.varCount_le_one
            (t := (.app (.var 0) (.var 0) : LambdaKappa (n + 2))) hh 0
          exact (by decide : ¬ 2 ≤ 1) hv |>.elim
        · exact (Bool.eq_false_or_eq_true _).resolve_left h
      simp [eagerAppRoot, hblocked, isConst, isConst_branches]
  | succ d ih =>
    have h : eagerKon (sourceBody d v vs) = sourceBody (d + 1) v vs := by
      cases d <;> rfl
    conv_rhs => rw [← h]
    exact .kon ih

private theorem eagerLam_sourceBody {n : Nat} (d : Nat) (v : Fin n) (vs : List (Fin n)) :
    eagerLam (sourceBody d v vs) = .lam (sourceBody d v vs) := by
  rw [eagerLam.eq_def, count_sourceBody]
  cases d <;> rfl

private theorem build_outer_app (htop : ∀ n, copy (.top : LambdaKappa n) = true)
    (hcopy : ∀ {n} (t : LambdaKappa n), copy t = true → IsAffine t)
    {n : Nat} (d : Nat) (v : Fin n) (vs : List (Fin n)) :
    EagerBuild copy (.app (.lam (sourceBody d v vs)) .top)
      (branches (outputBranch d) v vs) := by
  have hf : EagerBuild copy (.lam (sourceBody d v vs)) (.lam (sourceBody d v vs)) := by
    conv_rhs => rw [← eagerLam_sourceBody d v vs]
    exact .lam (build_sourceBody hcopy d v vs)
  have he : eagerAppRoot copy (.lam (sourceBody d v vs)) .top =
      some ⟨_, .beta (.inl (by rw [count_sourceBody]; exact Nat.le_refl _))⟩ := by
    simp [eagerAppRoot, count_sourceBody]
  refine .appStep hf .top he ?_
  change EagerBuild copy ((sourceBody d v vs).substZero .top) _
  rw [subst_sourceBody]
  exact build_openedBody htop d v vs

private theorem nodes_wrapKon {n : Nat} (d : Nat) (a : LambdaKappa n) :
    nodes (wrapKon d a) = d + nodes a := by
  induction d with
  | zero => exact (Nat.zero_add _).symm
  | succ d ih =>
    change 1 + nodes (wrapKon d a) = _
    rw [ih]
    omega

private theorem nodes_branches {n : Nat} (k : Nat) (leaf : Fin n → LambdaKappa n)
    (h : ∀ v, nodes (leaf v) = k) (v : Fin n) (vs : List (Fin n)) :
    nodes (branches leaf v vs) = (vs.length + 1) * k + vs.length := by
  induction vs with
  | nil => simpa [branches] using h v
  | cons w ws ih =>
    change 1 + nodes (leaf w) + nodes (branches leaf v ws) = _
    rw [h, ih, List.length_cons, Nat.add_mul (ws.length + 1) 1 k]
    omega

/-- One outer application can grow quadratically if the copy policy admits
TOP and only copies affine terms. With `m + 1` branches and `m` constant
binders, the input has `3 * m + 11` nodes and each output branch has
`m + 3` nodes. -/
theorem eager_quadratic_of_copy_top (htop : ∀ n, copy (.top : LambdaKappa n) = true)
    (hcopy : ∀ {n} (t : LambdaKappa n), copy t = true → IsAffine t) (m : Nat) :
    ∃ (lhs rhs : LambdaKappa (m + 1)),
      EagerBuild copy lhs rhs ∧ nodes lhs = 3 * m + 11 ∧
        nodes rhs = (m + 1) * (m + 3) + m := by
  let vs := (List.finRange m).map Fin.succ
  have hlen : vs.length = m := by simp [vs]
  refine ⟨.app (.lam (sourceBody m 0 vs)) .top, branches (outputBranch m) 0 vs,
    build_outer_app htop hcopy m 0 vs, ?_, ?_⟩
  · change 1 + (1 + nodes (wrapKon m (.app (branches .var (Fin.succ 0) (vs.map Fin.succ))
      (.app (.var 0) delta)))) + 1 = _
    rw [nodes_wrapKon]
    change 1 + (1 + (m + (1 + nodes (branches .var (Fin.succ 0) (vs.map Fin.succ)) + 6))) + 1 = _
    rw [nodes_branches 1 .var (fun _ => rfl), List.length_map, hlen]
    omega
  · rw [nodes_branches (m + 3) (outputBranch m) (fun v => by
      rw [outputBranch, nodes_wrapKon]
      rfl),
      hlen]

theorem eager_atoms_quadratic (m : Nat) :
    ∃ (lhs rhs : LambdaKappa (m + 1)),
      EagerBuild atomsOnly lhs rhs ∧ nodes lhs = 3 * m + 11 ∧
        nodes rhs = (m + 1) * (m + 3) + m := by
  apply eager_quadratic_of_copy_top (fun _ => rfl)
  intro n t h
  cases t with
  | var | bot | top => trivial
  | app | join | kon | lam => cases h

theorem eager_capped_quadratic (w : Weights) {cap : Nat} (hcap : w.top ≤ cap) (m : Nat) :
    ∃ (lhs rhs : LambdaKappa (m + 1)),
      EagerBuild (cappedAffineCopy w cap) lhs rhs ∧ nodes lhs = 3 * m + 11 ∧
        nodes rhs = (m + 1) * (m + 3) + m := by
  apply eager_quadratic_of_copy_top
  · intro n
    simp [cappedAffineCopy, isAffine, complexity, hcap]
  · intro n t h
    exact (isAffine_eq_true t).mp (Bool.and_eq_true_iff.mp h).1

/-- No uniform linear bound (even with an additive constant) holds for the
expanded tree size of the atoms-only binary rebuild. -/
theorem eager_atoms_no_linear_bound (slope offset : Nat) :
    ∃ (n : Nat) (lhs rhs : LambdaKappa n),
      EagerBuild atomsOnly lhs rhs ∧ slope * nodes lhs + offset < nodes rhs := by
  let m := 11 * (slope + offset + 1)
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨lhs, rhs, h, hi, ho⟩ := eager_atoms_quadratic m
  refine ⟨m + 1, lhs, rhs, h, ?_⟩
  rw [hi, ho]
  have hinput : slope * (3 * m + 11) ≤ 4 * slope * m := calc
    _ ≤ slope * (4 * m) := Nat.mul_le_mul_left slope (by dsimp [m]; omega)
    _ = _ := by ac_rfl
  have hoffset : offset ≤ offset * m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left offset hm
  have houtput : (4 * slope + offset) * m < (m + 1) * m :=
    Nat.mul_lt_mul_of_pos_right (by dsimp [m]; omega) hm
  have hout : (m + 1) * m ≤ (m + 1) * (m + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul] at houtput
  omega


private theorem outputBranch_injective {n : Nat} :
    Function.Injective (fun p : Nat × Fin n => outputBranch p.1 p.2) := by
  rintro ⟨d, v⟩ ⟨e, u⟩ h
  change outputBranch d v = outputBranch e u at h
  induction d generalizing e with
  | zero =>
    cases e with
    | zero =>
      change LambdaKappa.app (.var v) .top = .app (.var u) .top at h
      cases h
      rfl
    | succ e =>
      change LambdaKappa.app (.var v) .top = .kon (outputBranch e u) at h
      cases h
  | succ d ih =>
    cases e with
    | zero =>
      change LambdaKappa.kon (outputBranch d v) = .app (.var u) .top at h
      cases h
    | succ e =>
      change LambdaKappa.kon (outputBranch d v) = .kon (outputBranch e u) at h
      have he := ih e (LambdaKappa.kon.inj h)
      cases he
      rfl

private theorem outputBranch_mem_scopedSubterms {n : Nat} (v : Fin n) {d m : Nat}
    (h : d ≤ m) : (⟨n, outputBranch d v⟩ : Sigma LambdaKappa) ∈
      scopedSubterms (outputBranch m v) := by
  induction m with
  | zero =>
    have he : d = 0 := by omega
    subst d
    rw [scopedSubterms.eq_def]
    exact List.mem_cons_self
  | succ m ih =>
    by_cases he : d = m + 1
    · subst d
      rw [scopedSubterms.eq_def]
      exact List.mem_cons_self
    · change (⟨n, outputBranch d v⟩ : Sigma LambdaKappa) ∈
        scopedSubterms (.kon (outputBranch m v))
      rw [scopedSubterms]
      exact List.mem_cons_of_mem _ (ih (by omega))

private theorem outputBranch_mem_branches {n : Nat} (m : Nat) (v : Fin n) (vs : List (Fin n))
    {d : Nat} (hd : d ≤ m) {u : Fin n} (hu : u ∈ v :: vs) :
    (⟨n, outputBranch d u⟩ : Sigma LambdaKappa) ∈
      scopedSubterms (branches (outputBranch m) v vs) := by
  induction vs with
  | nil =>
    obtain rfl := List.mem_singleton.mp hu
    exact outputBranch_mem_scopedSubterms u hd
  | cons a as ih =>
    rw [branches, scopedSubterms]
    apply List.mem_cons_of_mem
    rw [List.mem_append]
    simp only [List.mem_cons] at hu
    rcases hu with h | h | h
    · exact .inr (ih (List.mem_cons.mpr (.inl h)))
    · subst a
      exact .inl (outputBranch_mem_scopedSubterms u hd)
    · exact .inr (ih (List.mem_cons.mpr (.inr h)))

/-- The quadratic atoms-only family has a distinct subterm for every pair
of a free head and a number of constant binders at most `m`. -/
theorem eager_atoms_quadratic_distinct (m : Nat) :
    ∃ (t u : LambdaKappa (m + 1)), EagerBuild atomsOnly t u ∧ nodes t = 3 * m + 11 ∧
      ∃ f : Fin (m + 1) × Fin (m + 1) → {s // s ∈ scopedSubterms u}, Function.Injective f := by
  let vs := (List.finRange m).map Fin.succ
  have hm (v : Fin (m + 1)) : v ∈ 0 :: vs := by
    refine Fin.cases List.mem_cons_self (fun i => List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)) v
  have h := build_outer_app (copy := atomsOnly) (fun _ => rfl) (by
    intro n t h
    cases t with
    | var | bot | top => trivial
    | app | join | lam | kon => cases h) m 0 vs
  refine ⟨_, _, h, ?_, fun p => ⟨⟨m + 1, outputBranch p.1.val p.2⟩,
    outputBranch_mem_branches m 0 vs (Nat.le_of_lt_succ p.1.isLt) (hm p.2)⟩, ?_⟩
  · change 1 + (1 + nodes (wrapKon m (.app (branches .var (Fin.succ 0) (vs.map Fin.succ))
      (.app (.var 0) delta)))) + 1 = _
    rw [nodes_wrapKon]
    change 1 + (1 + (m + (1 + nodes (branches .var (Fin.succ 0) (vs.map Fin.succ)) + 6))) + 1 = _
    have hlen : vs.length = m := by simp [vs]
    rw [nodes_branches 1 .var (fun _ => rfl), List.length_map, hlen]
    omega
  · intro p q eq
    have he := congrArg Subtype.val eq
    have hs : outputBranch p.1.val p.2 = outputBranch q.1.val q.2 := by
      injection he
    have hp := outputBranch_injective (n := m + 1) (a₁ := (p.1.val, p.2))
      (a₂ := (q.1.val, q.2)) hs
    have hv := congrArg (fun t : Nat × Fin (m + 1) => t.2) hp
    exact Prod.ext (Fin.ext (congrArg Prod.fst hp)) hv

end Hstar.LambdaKappa
