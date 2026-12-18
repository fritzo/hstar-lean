module

public import Hstar.Diffusion.Quadratic.ErasingExterior

/-!
# Exact critical surface for a single left-erasing equation `e x = a`
-/

@[expose] public section
noncomputable section
namespace Hstar.Diffusion.Quadratic

variable {A : Type}

open Filter Topology

/-- Congruence closure of the single universally quantified erasing equation `e x = a`. -/
inductive ErasingCongr (e a : A) : Expr A Unit → Expr A Unit → Prop
  | erase (t : Expr A Unit) : ErasingCongr e a (.node () (.const e) t) (.const a)
  | refl (s) : ErasingCongr e a s s
  | symm {s t} : ErasingCongr e a s t → ErasingCongr e a t s
  | trans {s t u} : ErasingCongr e a s t → ErasingCongr e a t u → ErasingCongr e a s u
  | node {s t u v} : ErasingCongr e a s t → ErasingCongr e a u v →
      ErasingCongr e a (.node () s u) (.node () t v)

/-- Normal forms for `e x = a`: no binary node has left child `const e`. -/
def ErasingNormal (e : A) : Expr A Unit → Prop
  | .const _ => True
  | .node () s t => s ≠ .const e ∧ ErasingNormal e s ∧ ErasingNormal e t

/-- Carrier of the quotient algebra presented by `∀ x, e x = a`. -/
abbrev ErasingTerm (A : Type) (e : A) := {t : Expr A Unit // ErasingNormal e t}

open Classical in
/-- The algebra with one binary operation and the single erasing equation `∀ x, e x = a`. -/
def singleErasing (A : Type) (e a : A) : Algebra A Unit (ErasingTerm A e) where
  gen c := ⟨.const c, trivial⟩
  op _ s t :=
    if h : s.1 = .const e then ⟨.const a, trivial⟩
    else ⟨.node () s.1 t.1, ⟨h, s.2, t.2⟩⟩

theorem singleErasing_erase (e a : A) (x : ErasingTerm A e) :
    (singleErasing A e a).op () ((singleErasing A e a).gen e) x =
      (singleErasing A e a).gen a := by
  simp [singleErasing]

theorem singleErasing_eval_normal (e a : A) (t : Expr A Unit) (ht : ErasingNormal e t) :
    t.eval (singleErasing A e a) = ⟨t, ht⟩ := by
  induction t with
  | const c => rfl
  | node b s u ihs ihu =>
    cases b
    obtain ⟨hne, hs, hu⟩ := ht
    rw [Expr.eval, ihs hs, ihu hu]
    apply Subtype.ext
    simp [singleErasing, hne]

theorem singleErasing_eval_surjective (e a : A) :
    Function.Surjective (Expr.eval (singleErasing A e a)) :=
  fun ⟨t, ht⟩ => ⟨t, singleErasing_eval_normal e a t ht⟩

theorem singleErasing_generated (e a : A) : Generated (singleErasing A e a) := by
  intro x
  obtain ⟨t, rfl⟩ := singleErasing_eval_surjective e a x
  exact ⟨_, t.builds (singleErasing A e a)⟩

private theorem eval_congr (e a : A) (t : Expr A Unit) :
    ErasingCongr e a t (t.eval (singleErasing A e a)).1 := by
  induction t with
  | const c => exact .refl _
  | node b s u ihs ihu =>
    cases b
    dsimp only [Expr.eval]
    generalize hs : s.eval (singleErasing A e a) = s' at ihs ⊢
    generalize hu : u.eval (singleErasing A e a) = u' at ihu ⊢
    by_cases h : s'.1 = .const e
    · have heq : ((singleErasing A e a).op () s' u').1 = .const a := by
        simp [singleErasing, h]
      rw [heq]
      refine .trans (.node ihs ihu) ?_
      rw [h]
      exact .erase _
    · have heq : ((singleErasing A e a).op () s' u').1 = .node () s'.1 u'.1 := by
        simp [singleErasing, h]
      rw [heq]
      exact .node ihs ihu

/-- `singleErasing A e a` is the exact quotient of the free algebra by `∀ x, e x = a`. -/
theorem singleErasing_exact_eq (e a : A) (s t : Expr A Unit) :
    s.eval (singleErasing A e a) = t.eval (singleErasing A e a) ↔ ErasingCongr e a s t := by
  constructor
  · intro h
    refine .trans (eval_congr e a s) ?_
    rw [h]
    exact .symm (eval_congr e a t)
  · intro h
    induction h with
    | erase u =>
      simp only [Expr.eval]
      exact singleErasing_erase e a _
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih jh => exact ih.trans jh
    | node _ _ ih jh => simp only [Expr.eval, ih, jh]

theorem singleErasing_infinite (e : A) {c : A} (hce : c ≠ e) :
    Infinite (ErasingTerm A e) := by
  have h : ∀ n : ℕ, ∃ x : ErasingTerm A e, x.1.leaves = n + 1 := by
    intro n
    induction n with
    | zero => exact ⟨⟨.const c, trivial⟩, rfl⟩
    | succ n ih =>
      obtain ⟨⟨t, ht⟩, hlen⟩ := ih
      have hne : Expr.const (B := Unit) c ≠ .const e := fun h => hce (by injection h)
      exact ⟨⟨.node () (.const c) t, ⟨hne, trivial, ht⟩⟩, by simp [Expr.leaves, hlen]; omega⟩
  choose f hf using h
  exact Infinite.of_injective f fun i j hij => by
    have := congrArg (fun x : ErasingTerm A e => x.1.leaves) hij
    rw [hf, hf] at this
    omega

/-- The single erasing row `e x = a` packaged as an `Erasing` structure. -/
def singleErasingData (A : Type) (e a : A) : Erasing (singleErasing A e a) where
  erases _ := {(singleErasing A e a).gen e}
  target _ _ := (singleErasing A e a).gen a
  eq_target b x hx y := by
    cases b
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact singleErasing_erase e a y

/-- Exterior of `singleErasing A e a`: all non-constant normal forms. -/
def singleErasingExterior (A : Type) (e a : A) :
    ErasingExterior (singleErasingData A e a) where
  outside x := ∃ s t, x.1 = .node () s t
  not_erasing b x hx he := by
    rcases hx with ⟨s, t, hst⟩
    change x ∈ ({(singleErasing A e a).gen e} : Set _) at he
    rw [Set.mem_singleton_iff] at he
    rw [he] at hst
    simp [singleErasing] at hst
  closed b x y hne _ := by
    cases b
    have hne' : x.1 ≠ .const e := fun h => hne (Subtype.ext h)
    exact ⟨x.1, y.1, by simp [singleErasing, hne']⟩
  disjoint b x y hne _ c hgen := by
    cases b
    have hne' : x.1 ≠ .const e := fun h => hne (Subtype.ext h)
    have h1 := congrArg Subtype.val hgen
    simp [singleErasing, hne'] at h1
  decode b x y hne _ c z w heq := by
    cases b; cases c
    have hne' : x.1 ≠ .const e := fun h => hne (Subtype.ext h)
    have h1 := congrArg Subtype.val heq
    simp only [singleErasing, hne', ↓reduceDIte] at h1
    split at h1
    · contradiction
    · injection h1 with _ hz hw
      exact ⟨rfl, Subtype.ext hz, Subtype.ext hw⟩

open Classical in
/-- Stationary probability of the erasing element `e`:
`ν(e)` when `a = e`, and `(1 - p) ν(e)` when `a ≠ e`. -/
def singleErasingMass (G : Grammar A Unit) (e a : A) : ℝ :=
  if a = e then G.generators.mass e else (1 - G.p) * G.generators.mass e

private theorem unit_expect (u : Law Unit) (f : Unit → ℝ) : u.expect f = f () := by
  have hf : f = fun _ => f () := funext fun x => by cases x; rfl
  rw [hf, Law.expect_const]

private theorem prob_eq_mass (G : Grammar A Unit) (e a : A) (u : Law (ErasingTerm A e)) :
    (singleErasingData A e a).prob G u = u.mass ((singleErasing A e a).gen e) := by
  classical
  unfold Erasing.prob
  rw [unit_expect]
  rfl

private theorem reset_mass_gen (G : Grammar A Unit) (e a c : A) :
    (reset G (singleErasing A e a)).mass ((singleErasing A e a).gen c) = G.generators.mass c := by
  classical
  unfold reset Law.mass
  rw [Law.expect_map]
  congr 1
  funext d
  have hinj : (singleErasing A e a).gen d = (singleErasing A e a).gen c ↔ d = c := by
    constructor
    · intro h; injection congrArg Subtype.val h
    · rintro rfl; rfl
  simp [hinj]

open Classical in
private theorem step_mass_ne (G : Grammar A Unit) {e a : A} (hne : a ≠ e)
    (u : Law (ErasingTerm A e)) :
    (step G (singleErasing A e a) u).mass ((singleErasing A e a).gen e) =
      (1 - G.p) * G.generators.mass e := by
  unfold Law.mass
  rw [expect_step, unit_expect]
  have hr : G.generators.expect (fun c =>
      if (singleErasing A e a).gen c = (singleErasing A e a).gen e then (1 : ℝ) else 0) =
      G.generators.expect (fun y => if y = e then 1 else 0) := by
    congr 1; funext c
    by_cases hc : c = e
    · simp [hc]
    · have hne' : (singleErasing A e a).gen c ≠ (singleErasing A e a).gen e := fun h =>
        hc (by injection congrArg Subtype.val h)
      simp [hc, hne']
  have h0 : ∀ x y : ErasingTerm A e,
      (singleErasing A e a).op () x y ≠ (singleErasing A e a).gen e := by
    intro x y h
    have h1 := congrArg Subtype.val h
    simp only [singleErasing] at h1
    split at h1
    · injection h1 with h2
      exact hne h2
    · contradiction
  have h2 : u.expect (fun x => u.expect fun y =>
      if (singleErasing A e a).op () x y = (singleErasing A e a).gen e then (1 : ℝ) else 0) = 0 := by
    simp [h0, Law.expect_const]
  calc
    _ = (1 - G.p) * G.generators.expect (fun y => if y = e then 1 else 0) + G.p * 0 := by
      congr 1
      · congr 1; convert hr
      · congr 1; convert h2
    _ = _ := by ring

open Classical in
private theorem step_mass_eq (G : Grammar A Unit) (e : A) (u : Law (ErasingTerm A e)) :
    (step G (singleErasing A e e) u).mass ((singleErasing A e e).gen e) =
      (1 - G.p) * G.generators.mass e + G.p * u.mass ((singleErasing A e e).gen e) := by
  unfold Law.mass
  rw [expect_step, unit_expect]
  have hr : G.generators.expect (fun c =>
      if (singleErasing A e e).gen c = (singleErasing A e e).gen e then (1 : ℝ) else 0) =
      G.generators.expect (fun y => if y = e then 1 else 0) := by
    congr 1; funext c
    by_cases hc : c = e
    · simp [hc]
    · have hne' : (singleErasing A e e).gen c ≠ (singleErasing A e e).gen e := fun h =>
        hc (by injection congrArg Subtype.val h)
      simp [hc, hne']
  have h2 : u.expect (fun x => u.expect fun y =>
      if (singleErasing A e e).op () x y = (singleErasing A e e).gen e then (1 : ℝ) else 0) =
      u.expect (fun y => if y = (singleErasing A e e).gen e then 1 else 0) := by
    congr 1; funext x
    by_cases hx : x = (singleErasing A e e).gen e
    · subst hx
      simp [singleErasing_erase, Law.expect_const]
    · have h0 : ∀ y, (singleErasing A e e).op () x y ≠ (singleErasing A e e).gen e := by
        intro y h
        have h1 := congrArg Subtype.val h
        have hx' : x.1 ≠ .const e := fun h' => hx (Subtype.ext h')
        simp [singleErasing, hx'] at h1
      simp [hx, h0, Law.expect_const]
  congr 1
  · congr 1; convert hr
  · congr 1; convert h2

theorem singleErasing_prob_eq (G : Grammar A Unit) (e a : A) {n : ℕ} (hn : 1 ≤ n) :
    (singleErasingData A e a).prob G (evolve G (singleErasing A e a) n) =
      singleErasingMass G e a := by
  classical
  rw [prob_eq_mass]
  unfold singleErasingMass
  split
  · next hae =>
    rcases hae with rfl
    clear hn
    induction n with
    | zero => exact reset_mass_gen G a a a
    | succ k ih =>
      rw [evolve, step_mass_eq, ih]
      ring
  · next hne =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [evolve]
    exact step_mass_ne G hne _

theorem singleErasing_prob_tendsto (G : Grammar A Unit) (e a : A) :
    Tendsto (fun n => (singleErasingData A e a).prob G (evolve G (singleErasing A e a) n))
      atTop (𝓝 (singleErasingMass G e a)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ hn =>
    (singleErasing_prob_eq G e a hn).symm)

theorem singleErasing_limitMass (G : Grammar A Unit) (h : Positive G) (e a : A) :
    (singleErasingData A e a).limitMass G = singleErasingMass G e a := by
  classical
  let K := singleErasingData A e a
  let M := singleErasing A e a
  have hmass_eq : ∀ n, K.mass G n = K.cut G n (atom (M.gen e)) := by
    intro n
    unfold Erasing.mass atom
    rw [unit_expect]
    rfl
  unfold singleErasingMass
  split
  · next hae =>
    rcases hae with rfl
    have hrec : ∀ n, K.mass G (n + 1) = (1 - G.p) * G.generators.mass a + G.p * K.mass G n := by
      intro n
      rw [hmass_eq, hmass_eq, Erasing.cut, unit_expect]
      have hr : (reset G M).expect (atom (M.gen a)) = G.generators.mass a := reset_mass_gen G a a a
      rw [hr]
      congr 1; congr 1
      have hinner : (fun x => if x ∈ K.erases () then atom (M.gen a) (K.target () x)
          else K.cut G n fun y => atom (M.gen a) (M.op () x y)) = atom (M.gen a) := by
        funext x
        by_cases hx : x = M.gen a
        · simp [K, M, singleErasingData, hx, atom]
        · have hne : x ∉ K.erases () := by simpa [K, singleErasingData] using hx
          have h0 : ∀ y, M.op () x y ≠ M.gen a := by
            intro y hy
            have h1 := congrArg Subtype.val hy
            have hx' : x.1 ≠ .const a := fun h => hx (Subtype.ext h)
            simp [M, singleErasing, hx'] at h1
          simp [hne, atom, hx, h0]
      rw [hinner]
    have ht := K.mass_tendsto G
    have hnext := (tendsto_add_atTop_iff_nat 1).mpr ht
    simp only [hrec] at hnext
    have heq : K.limitMass G = (1 - G.p) * G.generators.mass a + G.p * K.limitMass G :=
      tendsto_nhds_unique hnext (tendsto_const_nhds.add (tendsto_const_nhds.mul ht))
    have h1p : 1 - G.p ≠ 0 := (sub_pos.mpr h.nullary).ne'
    have hmul : (1 - G.p) * K.limitMass G = (1 - G.p) * G.generators.mass a := by linarith
    exact mul_left_cancel₀ h1p hmul
  · next hne =>
    have hconst : ∀ n ≥ 1, K.mass G n = (1 - G.p) * G.generators.mass e := by
      intro n hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hmass_eq, Erasing.cut, unit_expect]
      have hr : (reset G M).expect (atom (M.gen e)) = G.generators.mass e := reset_mass_gen G e a e
      rw [hr]
      have h0 : (fun x => if x ∈ K.erases () then atom (M.gen e) (K.target () x)
          else K.cut G k fun y => atom (M.gen e) (M.op () x y)) = fun _ => 0 := by
        funext x
        by_cases hx : x ∈ K.erases ()
        · have hta : K.target () x ≠ M.gen e := fun h => hne (by injection congrArg Subtype.val h)
          simp [hx, atom, hta]
        · have hne' : x.1 ≠ .const e := fun h => hx (Subtype.ext h)
          have h0' : ∀ y, M.op () x y ≠ M.gen e := by
            intro y hy
            have h1 := congrArg Subtype.val hy
            simp [M, singleErasing, hne'] at h1
          simp [hx, atom, h0']
      rw [h0, K.cut_zero, mul_zero, add_zero]
    exact tendsto_nhds_unique (K.mass_tendsto G)
      (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ hn => (hconst _ hn).symm))

private theorem singleErasing_outside_node (e a : A) (x : ErasingTerm A e)
    (h : ∃ s t, x.1 = .node () s t) : (singleErasingExterior A e a).outside x := h

private theorem singleErasing_outside_ball (e a : A) (x : ErasingTerm A e)
    (hx : x ∉ ball (singleErasing A e a) 1) : (singleErasingExterior A e a).outside x := by
  rcases x with ⟨t, ht⟩
  cases t with
  | const d => exact (hx ⟨1, le_rfl, .gen d⟩).elim
  | node b s u =>
    cases b
    exact ⟨s, u, rfl⟩

theorem singleErasing_boundedEntropy_iff (G : Grammar A Unit) (h : Positive G)
    (e a : A) {c : A} (hce : c ≠ e) :
    BoundedEntropy G (singleErasing A e a) ↔ G.p * (2 - singleErasingMass G e a) < 1 := by
  let K := singleErasingData A e a
  have hlim_m : K.limitMass G = singleErasingMass G e a := singleErasing_limitMass G h e a
  have hlim : Tendsto (fun n => K.prob G (evolve G (singleErasing A e a) n))
      atTop (𝓝 (K.limitMass G)) := by
    rw [hlim_m]
    exact singleErasing_prob_tendsto G e a
  let witness : ErasingTerm A e := (singleErasing A e a).op ()
    ((singleErasing A e a).gen c) ((singleErasing A e a).gen c)
  have hw_out : (singleErasingExterior A e a).outside witness :=
    singleErasing_outside_node e a witness
      ⟨.const c, .const c, by simp [witness, singleErasing, hce]⟩
  have hw_build : Builds (singleErasing A e a) witness 2 :=
    .op () (.gen c) (.gen c)
  constructor
  · intro hb
    by_contra! hge
    rcases hge.eq_or_lt with heq | hgt
    · exact (singleErasingExterior A e a).not_boundedEntropy_of_eq G h (singleErasing_generated e a)
        (by rw [hlim_m]; exact heq.symm) witness hw_out hb
    · exact (singleErasingExterior A e a).not_boundedEntropy_of_gt G h hlim
        (by rw [hlim_m]; exact hgt) hw_out hw_build hb
  · intro hlt
    exact K.boundedEntropy_of_lt G h.binary h.nullary (by rw [hlim_m]; exact hlt)

theorem singleErasing_tight_iff [Finite A] (G : Grammar A Unit) (h : Positive G)
    (e a : A) {c : A} (hce : c ≠ e) :
    Tight G (singleErasing A e a) ↔ G.p * (2 - singleErasingMass G e a) ≤ 1 := by
  let K := singleErasingData A e a
  let := singleErasing_infinite e hce
  have hlim_m : K.limitMass G = singleErasingMass G e a := singleErasing_limitMass G h e a
  have hlim : Tendsto (fun n => K.prob G (evolve G (singleErasing A e a) n))
      atTop (𝓝 (K.limitMass G)) := by
    rw [hlim_m]
    exact singleErasing_prob_tendsto G e a
  have he : ∀ b x, x ∈ (singleErasingData A e a).erases b → x ∈ ball (singleErasing A e a) 1 := by
    intro b x hx
    change x ∈ ({(singleErasing A e a).gen e} : Set _) at hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨1, le_rfl, hx ▸ .gen e⟩
  constructor
  · intro ht
    by_contra! hgt
    exact (singleErasingExterior A e a).not_tight G h (singleErasing_generated e a) hlim
      (by rw [hlim_m]; exact hgt) he (singleErasing_outside_ball e a) ht
  · intro hle
    exact K.tight_of_le G (singleErasing_generated e a) (by rw [hlim_m]; exact hle)

theorem singleErasing_critical_limit (G : Grammar A Unit) (h : Positive G)
    (e a : A) {c : A} (hce : c ≠ e) (hp : G.p * (2 - singleErasingMass G e a) = 1) :
    (singleErasingData A e a).AtomLimit G ∧
      HasSum ((singleErasingData A e a).lowerMass G) 1 ∧
      ¬ FiniteEntropy ((singleErasingData A e a).lowerMass G) := by
  let K := singleErasingData A e a
  have hlim_m : K.limitMass G = singleErasingMass G e a := singleErasing_limitMass G h e a
  have hp' : G.p * (2 - K.limitMass G) = 1 := by rw [hlim_m]; exact hp
  let witness : ErasingTerm A e := (singleErasing A e a).op ()
    ((singleErasing A e a).gen c) ((singleErasing A e a).gen c)
  have hw_out : (singleErasingExterior A e a).outside witness :=
    singleErasing_outside_node e a witness
      ⟨.const c, .const c, by simp [witness, singleErasing, hce]⟩
  exact ⟨(K.limit_of_le G hp'.le).1, (K.limit_of_le G hp'.le).2,
    (singleErasingExterior A e a).infiniteEntropy G h (singleErasing_generated e a) hp' witness hw_out⟩

theorem singleErasing_escape [Finite A] (G : Grammar A Unit) (h : Positive G)
    (e a : A) {c : A} (hce : c ≠ e) (hp : 1 < G.p * (2 - singleErasingMass G e a)) :
    (singleErasingData A e a).AtomLimit G ∧
      HasSum ((singleErasingData A e a).lowerMass G)
        ((1 - G.p + G.p * singleErasingMass G e a) / G.p) := by
  let K := singleErasingData A e a
  let := singleErasing_infinite e hce
  have hlim_m : K.limitMass G = singleErasingMass G e a := singleErasing_limitMass G h e a
  have hlim : Tendsto (fun n => K.prob G (evolve G (singleErasing A e a) n))
      atTop (𝓝 (K.limitMass G)) := by
    rw [hlim_m]
    exact singleErasing_prob_tendsto G e a
  have he : ∀ b x, x ∈ (singleErasingData A e a).erases b → x ∈ ball (singleErasing A e a) 1 := by
    intro b x hx
    change x ∈ ({(singleErasing A e a).gen e} : Set _) at hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨1, le_rfl, hx ▸ .gen e⟩
  refine ⟨(singleErasingExterior A e a).atomLimit G h (singleErasing_generated e a) hlim he
    (singleErasing_outside_ball e a), ?_⟩
  have hsum := K.lowerMass_hasSum G
  simpa [Erasing.retention, hlim_m, hp.not_ge] using hsum

end Hstar.Diffusion.Quadratic
