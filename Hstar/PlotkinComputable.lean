module

public import Hstar.PartrecCompiler
public import Mathlib.Computability.RE

/-!
# Plotkin's computable elements are SKJ-definable

Finite elements are numbered by trees of steps and joins. At each type one closed
program decodes a number into the element's realizer, and another into its test.
If the codes below `d` are recursively enumerable, joining the decoded realizers
with `Y` realizes `d`. This is the analogue of Plotkin's Theorem 5.1, with `J` and
`Y` in place of his parallel conditional and existential.
-/

@[expose] public noncomputable section

namespace Hstar.PlotkinNat

open Observation Observation.Behavior OmegaCompletePartialOrder Ty
open Hstar.Plotkin (idB id_app idB_ne_bot num)
open Hstar.PartrecCompiler

local infixl:75 " ⋆ " => Expr.app
local notation "v0" => Expr.var 0
local notation "v1" => Expr.var 1
local notation "v2" => Expr.var 2
local notation "v3" => Expr.var 3

/-! ## Numbering the finite elements -/

def boolOf : ℕ → Part Bool
  | 0 => Part.none
  | 1 => Part.some true
  | _ + 2 => Part.some false

def natOf : ℕ → Part ℕ
  | 0 => Part.none
  | m + 1 => Part.some m

/-- `Coded σ n d`: the number `n` is a tree of steps and joins denoting `d`. -/
inductive Coded : (σ : Ty) → ℕ → σ.dom → Prop
  | bool (n : ℕ) : Coded .o n (boolOf n)
  | nat (n : ℕ) : Coded .iota n (natOf n)
  | step {a b : Ty} {x y : ℕ} {p : a.dom} {q : b.dom} {h : (Ty.arr a b).dom} :
      Coded a x p → Coded b y q → (∀ z, p ≤ z → ap h z = q) →
      (∀ z, ¬ p ≤ z → ∀ w, ap h z ≤ w) → Coded (.arr a b) (Nat.pair 0 (Nat.pair x y)) h
  | join {a b : Ty} {x y : ℕ} {f g h : (Ty.arr a b).dom} :
      Coded (.arr a b) x f → Coded (.arr a b) y g → PLub (.arr a b) f g h →
      Coded (.arr a b) (Nat.pair 1 (Nat.pair x y)) h

/-- Plotkin's computable elements: the codes of finite elements below `d` are r.e. -/
def IsComputable (σ : Ty) (d : σ.dom) : Prop :=
  REPred fun n => ∃ e, Coded σ n e ∧ e ≤ d

/-- `W` is a set of codes of finite elements below `d` whose elements reach every
compact element below `d`. -/
def Generates (σ : Ty) (d : σ.dom) (W : ℕ → Prop) : Prop :=
  (∀ n, W n → ∃ e, Coded σ n e ∧ e ≤ d) ∧
    ∀ q : σ.dom, Compact q → q ≤ d → ∃ n, W n ∧ ∃ e, Coded σ n e ∧ q ≤ e

/-- `d` is the limit of a recursively enumerable set of finite elements. -/
def IsEnumerable (σ : Ty) (d : σ.dom) : Prop :=
  ∃ W : ℕ → Prop, REPred W ∧ Generates σ d W

theorem exists_boolOf (d : Part Bool) : ∃ n, boolOf n = d := by
  by_cases hd : d.Dom
  · have hs : d = Part.some (d.get hd) := Part.eq_some_iff.mpr (Part.get_mem hd)
    cases hv : d.get hd with
    | true => exact ⟨1, by rw [hs, hv]; rfl⟩
    | false => exact ⟨2, by rw [hs, hv]; rfl⟩
  · exact ⟨0, (Part.eq_none_iff'.mpr hd).symm⟩

theorem exists_natOf (d : Part ℕ) : ∃ n, natOf n = d := by
  rcases part_cases d with rfl | ⟨m, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨m + 1, rfl⟩

/-- Every finite element has a code. -/
theorem exists_coded {σ : Ty} {d : σ.dom} (hd : FiniteEl σ d) : ∃ n, Coded σ n d := by
  induction hd with
  | bool d =>
      obtain ⟨n, rfl⟩ := exists_boolOf d
      exact ⟨n, .bool n⟩
  | nat d =>
      obtain ⟨n, rfl⟩ := exists_natOf d
      exact ⟨n, .nat n⟩
  | step _ _ hup hlow ihp ihq =>
      obtain ⟨x, hx⟩ := ihp
      obtain ⟨y, hy⟩ := ihq
      exact ⟨_, .step hx hy hup hlow⟩
  | join _ _ hl ihf ihg =>
      obtain ⟨x, hx⟩ := ihf
      obtain ⟨y, hy⟩ := ihg
      exact ⟨_, .join hx hy hl⟩

/-! ## Ground decoders -/

theorem partTest_none {α : Type} (C : GroundCode α) :
    C.partTest Part.none = app (Algebra.denote .k) idB := by
  rw [GroundCode.partTest, dite_eq_right (by simp)]

theorem partTest_some {α : Type} (C : GroundCode α) (v : α) :
    C.partTest (Part.some v) = C.test v := by
  rw [GroundCode.partTest, dite_eq_left (by simp)]
  rfl

def boolRS : Behavior := lam1 (v0 ⋆ cst kB ⋆ (cst kB ⋆ cst falseSelector))
def boolR : Behavior := lam1 (v0 ⋆ cst ⊥ ⋆ cst boolRS)
def boolTS : Behavior :=
  lam1 (v0 ⋆ cst (boolCode.test true) ⋆ (cst kB ⋆ cst (boolCode.test false)))
def boolT : Behavior := lam1 (v0 ⋆ (cst kB ⋆ cst idB) ⋆ cst boolTS)

theorem boolRS_apply (m : Behavior) :
    app boolRS m = app (app m kB) (app kB falseSelector) := by
  unfold boolRS; beta

theorem boolTS_apply (m : Behavior) :
    app boolTS m = app (app m (boolCode.test true)) (app kB (boolCode.test false)) := by
  unfold boolTS; beta

theorem boolCode_some (v : Bool) : boolCode.val (Part.some v) = boolCode.code v :=
  boolCode.val_of_mem (Part.mem_some v)

theorem boolR_num (n : ℕ) : app boolR (num n) = boolCode.val (boolOf n) := by
  have h : app boolR (num n) = app (app (num n) ⊥) boolRS := by unfold boolR; beta
  rw [h]
  match n with
  | 0 =>
      rw [num_zero, kB_apply]
      exact (boolCode.val_of_not_dom (by simp [boolOf])).symm
  | 1 =>
      rw [num_succ_apply, boolRS_apply, num_zero, kB_apply]
      change _ = boolCode.val (Part.some true)
      rw [boolCode_some]
      simp [boolCode, kB]
  | m + 2 =>
      rw [num_succ_apply, boolRS_apply, num_succ_apply, kB_apply]
      change _ = boolCode.val (Part.some false)
      rw [boolCode_some]
      simp [boolCode]

theorem boolT_num (n : ℕ) : app boolT (num n) = boolCode.partTest (boolOf n) := by
  have h : app boolT (num n) = app (app (num n) (app kB idB)) boolTS := by unfold boolT; beta
  rw [h]
  match n with
  | 0 =>
      rw [num_zero, kB_apply]
      exact (partTest_none boolCode).symm
  | 1 =>
      rw [num_succ_apply, boolTS_apply, num_zero, kB_apply]
      exact (partTest_some boolCode true).symm
  | m + 2 =>
      rw [num_succ_apply, boolTS_apply, num_succ_apply, kB_apply]
      exact (partTest_some boolCode false).symm

def natR : Behavior := lam1 (v0 ⋆ cst ⊥ ⋆ cst idB)
def natTS : Behavior := lam2 (cst force ⋆ v0 ⋆ (cst eqC ⋆ v1))
def natT : Behavior := lam1 (v0 ⋆ (cst kB ⋆ cst idB) ⋆ cst natTS)

theorem natR_num (n : ℕ) : app natR (num n) = natCode.val (natOf n) := by
  have h : app natR (num n) = app (app (num n) ⊥) idB := by unfold natR; beta
  rw [h]
  cases n with
  | zero =>
      rw [num_zero, kB_apply]
      exact natCode_val_none.symm
  | succ m =>
      rw [num_succ_apply, id_app]
      exact (natCode_val_some m).symm

theorem natT_spec (n : ℕ) (e : Part ℕ) :
    (natOf n ≤ e → app (app natT (num n)) (natCode.val e) = idB) ∧
      (¬ natOf n ≤ e → app (app natT (num n)) (natCode.val e) = ⊥) := by
  have h : app natT (num n) = app (app (num n) (app kB idB)) natTS := by unfold natT; beta
  rw [h]
  cases n with
  | zero =>
      rw [num_zero, kB_apply, kB_apply]
      exact ⟨fun _ => rfl, fun hn => absurd (fun v hv => absurd hv (Part.notMem_none v)) hn⟩
  | succ m =>
      rw [num_succ_apply]
      have hs : app (app natTS (num m)) (natCode.val e) =
          app (app force (natCode.val e)) (app eqC (num m)) := by unfold natTS; beta
      rw [hs]
      change (Part.some m ≤ e → _) ∧ (¬ Part.some m ≤ e → _)
      rcases part_cases e with rfl | ⟨v, rfl⟩
      · rw [natCode_val_none, force_bot]
        exact ⟨fun hle => absurd (hle m (Part.mem_some m)) (Part.notMem_none m), fun _ => rfl⟩
      · rw [natCode_val_some, force_num, eq_num]
        by_cases hmv : m = v
        · subst hmv
          simp
        · have hn : ¬ Part.some m ≤ Part.some v := fun hle =>
            hmv (Part.mem_some_iff.mp (hle m (Part.mem_some m)))
          simp [hmv, hn]

/-! ## Arrow decoders -/

/-- `\c t x. c x t`. -/
def stepC : Behavior := lam3 (v2 ⋆ v0 ⋆ v1)
/-- `\u c h. c (h u)`. -/
def atC : Behavior := lam3 (v1 ⋆ (v0 ⋆ v2))
/-- `\c d h. c h (d h)`. -/
def andC : Behavior := lam3 (v2 ⋆ v0 ⋆ (v1 ⋆ v0))

theorem stepC_apply (c t x : Behavior) : app (app (app stepC c) t) x = app (app c x) t := by
  unfold stepC; beta

theorem atC_apply (u c h : Behavior) : app (app (app atC u) c) h = app c (app h u) := by
  unfold atC; beta

theorem andC_apply (c d h : Behavior) :
    app (app (app andC c) d) h = app (app c h) (app d h) := by
  unfold andC; beta

/-- `\ca rb r n. tag n (step (ca x) (rb y)) (K (r x | r y))`. -/
def arrRStep : Behavior := lam4
  (cst leftC ⋆ v0
    ⋆ (cst stepC ⋆ (v3 ⋆ (cst leftC ⋆ (cst rightC ⋆ v0))) ⋆ (v2 ⋆ (cst rightC ⋆ (cst rightC ⋆ v0))))
    ⋆ (cst kB ⋆ (.const .j ⋆ (v1 ⋆ (cst leftC ⋆ (cst rightC ⋆ v0)))
        ⋆ (v1 ⋆ (cst rightC ⋆ (cst rightC ⋆ v0))))))

/-- `\ra cb c n. tag n (at (ra x) (cb y)) (K (and (c x) (c y)))`. -/
def arrTStep : Behavior := lam4
  (cst leftC ⋆ v0
    ⋆ (cst atC ⋆ (v3 ⋆ (cst leftC ⋆ (cst rightC ⋆ v0))) ⋆ (v2 ⋆ (cst rightC ⋆ (cst rightC ⋆ v0))))
    ⋆ (cst kB ⋆ (cst andC ⋆ (v1 ⋆ (cst leftC ⋆ (cst rightC ⋆ v0)))
        ⋆ (v1 ⋆ (cst rightC ⋆ (cst rightC ⋆ v0))))))

/-- The realizer and test decoders at each type. -/
def decode : Ty → Behavior × Behavior
  | .o => (boolR, boolT)
  | .iota => (natR, natT)
  | .arr a b =>
      (fixed (app (app arrRStep (decode a).2) (decode b).1),
        fixed (app (app arrTStep (decode a).1) (decode b).2))

theorem arrRStep_apply (ca rb r n : Behavior) :
    app (app (app (app arrRStep ca) rb) r) n =
      app (app (app leftC n)
        (app (app stepC (app ca (app leftC (app rightC n))))
          (app rb (app rightC (app rightC n)))))
        (app kB (app r (app leftC (app rightC n)) ⊔ app r (app rightC (app rightC n)))) := by
  unfold arrRStep
  simp only [lam4_apply, Algebra.eval, eval_cst]
  change app (app (app leftC n) _) (app kB (app (app (Algebra.denote .j) _) _)) = _
  rw [j_apply]
  rfl

theorem arrTStep_apply (ra cb c n : Behavior) :
    app (app (app (app arrTStep ra) cb) c) n =
      app (app (app leftC n)
        (app (app atC (app ra (app leftC (app rightC n))))
          (app cb (app rightC (app rightC n)))))
        (app kB (app (app andC (app c (app leftC (app rightC n))))
          (app c (app rightC (app rightC n))))) := by
  unfold arrTStep; beta

theorem left_right_pair (t x y : ℕ) :
    app leftC (num (Nat.pair t (Nat.pair x y))) = num t ∧
    app leftC (app rightC (num (Nat.pair t (Nat.pair x y)))) = num x ∧
    app rightC (app rightC (num (Nat.pair t (Nat.pair x y)))) = num y := by
  simp only [left_num, right_num, Nat.unpair_pair]
  exact ⟨trivial, trivial, trivial⟩

section Unfold

variable (a b : Ty) (x y : ℕ)

theorem decodeR_step :
    app (decode (.arr a b)).1 (num (Nat.pair 0 (Nat.pair x y))) =
      app (app stepC (app (decode a).2 (num x))) (app (decode b).1 (num y)) := by
  obtain ⟨h1, h2, h3⟩ := left_right_pair 0 x y
  have hu := fixed_unfold (app (app arrRStep (decode a).2) (decode b).1)
  change app (fixed _) _ = _
  rw [hu, arrRStep_apply, h1, h2, h3, num_zero, kB_apply]

theorem decodeR_join :
    app (decode (.arr a b)).1 (num (Nat.pair 1 (Nat.pair x y))) =
      app (decode (.arr a b)).1 (num x) ⊔ app (decode (.arr a b)).1 (num y) := by
  obtain ⟨h1, h2, h3⟩ := left_right_pair 1 x y
  have hu := fixed_unfold (app (app arrRStep (decode a).2) (decode b).1)
  change app (fixed _) _ = app (fixed _) _ ⊔ app (fixed _) _
  conv_lhs => rw [hu]
  rw [arrRStep_apply, h1, h2, h3, show (1 : ℕ) = 0 + 1 from rfl, num_succ_apply, kB_apply]

theorem decodeT_step :
    app (decode (.arr a b)).2 (num (Nat.pair 0 (Nat.pair x y))) =
      app (app atC (app (decode a).1 (num x))) (app (decode b).2 (num y)) := by
  obtain ⟨h1, h2, h3⟩ := left_right_pair 0 x y
  have hu := fixed_unfold (app (app arrTStep (decode a).1) (decode b).2)
  change app (fixed _) _ = _
  rw [hu, arrTStep_apply, h1, h2, h3, num_zero, kB_apply]

theorem decodeT_join :
    app (decode (.arr a b)).2 (num (Nat.pair 1 (Nat.pair x y))) =
      app (app andC (app (decode (.arr a b)).2 (num x))) (app (decode (.arr a b)).2 (num y)) := by
  obtain ⟨h1, h2, h3⟩ := left_right_pair 1 x y
  have hu := fixed_unfold (app (app arrTStep (decode a).1) (decode b).2)
  change app (fixed _) _ = app (app andC (app (fixed _) _)) (app (fixed _) _)
  conv_lhs => rw [hu]
  rw [arrTStep_apply, h1, h2, h3, show (1 : ℕ) = 0 + 1 from rfl, num_succ_apply, kB_apply]

end Unfold

/-- `c` tests whether a realized element lies above `d`. -/
def TestsAbove (σ : Ty) (d : σ.dom) (c : Behavior) : Prop :=
  ∀ (e : σ.dom) (x : Behavior), Realizes σ e x →
    (d ≤ e → app c x = idB) ∧ (¬ d ≤ e → app c x = ⊥)

/-- PL6c: one program per type decodes each code into a realizer and a test. -/
theorem decode_spec {σ : Ty} {n : ℕ} {d : σ.dom} (hd : Coded σ n d) :
    Realizes σ d (app (decode σ).1 (num n)) ∧ TestsAbove σ d (app (decode σ).2 (num n)) := by
  induction hd with
  | bool n =>
      refine ⟨boolR_num n, fun e x hx => ?_⟩
      change x = _ at hx
      subst hx
      change (_ → app (app boolT (num n)) _ = _) ∧ (_ → app (app boolT (num n)) _ = _)
      rw [boolT_num]
      exact boolCode.partTest_spec _ e
  | nat n =>
      refine ⟨natR_num n, fun e x hx => ?_⟩
      change x = _ at hx
      subst hx
      exact natT_spec n e
  | @step a b x y p q h _ _ hup hlow ihp ihq =>
      obtain ⟨htp, hcp⟩ := ihp
      obtain ⟨htq, hcq⟩ := ihq
      rw [decodeR_step, decodeT_step]
      refine ⟨?_, ?_⟩
      · intro e u hu
        rw [stepC_apply]
        by_cases hpe : p ≤ e
        · rw [(hcp e u hu).1 hpe, id_app, hup e hpe]
          exact htq
        · rw [(hcp e u hu).2 hpe, bot_apply]
          exact realizes_bot b (hlow e hpe)
      · intro g k hk
        have hiff : h ≤ g ↔ q ≤ ap g p := by
          constructor
          · intro hle
            have := le_arr.mp hle p
            rwa [hup p le_rfl] at this
          · intro hle
            refine le_arr.mpr fun z => ?_
            by_cases hpz : p ≤ z
            · rw [hup z hpz]
              exact hle.trans (ap_mono g hpz)
            · exact hlow z hpz _
        have hv := hcq (ap g p) (app k _) (hk p _ htp)
        rw [atC_apply]
        exact ⟨fun hle => hv.1 (hiff.mp hle), fun hle => hv.2 fun hq => hle (hiff.mpr hq)⟩
  | @join a b x y f g h _ _ hl ihf ihg =>
      obtain ⟨htf, hcf⟩ := ihf
      obtain ⟨htg, hcg⟩ := ihg
      rw [decodeR_join, decodeT_join]
      refine ⟨realizes_plub (.arr a b) hl htf htg, fun e z hz => ?_⟩
      have hiff := plub_le (.arr a b) (e := e) hl
      rw [andC_apply]
      constructor
      · intro hle
        obtain ⟨h1, h2⟩ := hiff.mp hle
        rw [(hcf e z hz).1 h1, (hcg e z hz).1 h2, id_app]
      · intro hle
        by_cases h1 : f ≤ e
        · have h2 : ¬ g ≤ e := fun h2 => hle (hiff.mpr ⟨h1, h2⟩)
          rw [(hcf e z hz).1 h1, (hcg e z hz).2 h2, id_app]
        · rw [(hcf e z hz).2 h1, bot_apply]

/-- A number codes at most one element. -/
theorem Coded.unique {σ : Ty} {n : ℕ} {d e : σ.dom} (hd : Coded σ n d) (he : Coded σ n e) :
    d = e := by
  obtain ⟨rd, td⟩ := decode_spec hd
  obtain ⟨re, te⟩ := decode_spec he
  have hself := (td d _ rd).1 le_rfl
  have hselfe := (te e _ re).1 le_rfl
  apply le_antisymm
  · by_contra hne
    rw [(td e _ re).2 hne] at hself
    exact idB_ne_bot hself.symm
  · by_contra hne
    rw [(te d _ rd).2 hne] at hselfe
    exact idB_ne_bot hselfe.symm

/-! ## Realizing a limit -/

theorem ground_limit {α : Type} (C : GroundCode α) {d : Part α} {T : Behavior}
    {J : ℕ → Behavior}
    (hfam : ∀ t, ∃ c : Part α, c ≤ d ∧ J t = C.val c)
    (hdense : ∀ q : Part α, q ≤ d → ∃ t, ∃ c : Part α, q ≤ c ∧ J t = C.val c)
    (hT : ∀ G z, app G T ≤ z ↔ ∀ t, app G (J t) ≤ z) : T = C.val d := by
  have hI (x : Behavior) : app idB x = x := id_app x
  apply le_antisymm
  · rw [← hI T]
    refine (hT idB _).mpr fun t => ?_
    obtain ⟨c, hc, hJ⟩ := hfam t
    rw [hI, hJ]
    exact C.val_mono hc
  · obtain ⟨t, c, hc, hJ⟩ := hdense d le_rfl
    have hle : J t ≤ T := by
      have := (hT idB T).mp (by rw [hI]) t
      rwa [hI] at this
    exact (C.val_mono hc).trans (hJ ▸ hle)

/-- A behavior that is the contextual limit of finite realizers realizes `d`. -/
theorem realizes_limit : ∀ (σ : Ty) {d : σ.dom} {T : Behavior} {J : ℕ → Behavior},
    (∀ t, ∃ c, c ≤ d ∧ Realizes σ c (J t)) →
    (∀ q : σ.dom, Compact q → q ≤ d → ∃ t c, q ≤ c ∧ Realizes σ c (J t)) →
    (∀ G z, app G T ≤ z ↔ ∀ t, app G (J t) ≤ z) → Realizes σ d T
  | .o, d, T, J, hfam, hdense, hT =>
      ground_limit boolCode (d := d) hfam
        (fun q hq => hdense q (compact_part q) hq) hT
  | .iota, d, T, J, hfam, hdense, hT =>
      ground_limit natCode (d := d) hfam
        (fun q hq => hdense q (compact_part q) hq) hT
  | .arr a b, d, T, J, hfam, hdense, hT => by
      intro x u hu
      refine realizes_limit b (J := fun t => app (J t) u) ?_ ?_ ?_
      · intro t
        obtain ⟨c, hc, hr⟩ := hfam t
        exact ⟨ap c x, le_arr.mp hc x, hr x u hu⟩
      · intro q hq hqd
        -- a compact part of the output comes from a compact part of the input
        let F : a.dom →𝒄 b.dom := d
        have hx : F x ≤ F (ωSup (approx a x)) := F.monotone (le_ωSup_approx a x)
        rw [show F (ωSup (approx a x)) = _ from F.map_ωSup' (approx a x)] at hx
        obtain ⟨k, hk⟩ := hq _ (hqd.trans hx)
        have hk' : q ≤ ap d (proj k a x) := hk
        have hp : Compact (proj k a x) := compact_proj k a x
        classical
        have hstep : stepEl (b := b) (proj k a x) q hp ≤ d := by
          refine le_arr.mpr fun z => ?_
          by_cases hz : proj k a x ≤ z
          · rw [stepEl_of_le q hp hz]
            exact hk'.trans (ap_mono d hz)
          · rw [stepEl_of_not_le q hp hz]
            exact dbot_le b _
        have hfin : FiniteEl (.arr a b) (stepEl (b := b) (proj k a x) q hp) :=
          finiteEl_step hp (finiteEl_iff_compact.mpr hp) (finiteEl_iff_compact.mpr hq)
        obtain ⟨t, c, hc, hr⟩ := hdense _ hfin.compact hstep
        refine ⟨t, ap c x, ?_, hr x u hu⟩
        have h1 := le_arr.mp hc (proj k a x)
        rw [stepEl_of_le q hp le_rfl] at h1
        exact h1.trans (ap_mono c (proj_le k a x))
      · intro G z
        have hbox (w : Behavior) : app (Algebra.comp G (box u)) w = app G (app w u) := by
          rw [Observation.Behavior.comp_apply, box_apply]
        have := hT (Algebra.comp G (box u)) z
        simpa only [hbox] using this

/-! ## Enumerating below a computable element -/

/-- `\g R r n. g n (R n) BOT | r (n+1)`. -/
def scanC : Behavior := lam4
  (.const .j ⋆ (v3 ⋆ v0 ⋆ (v2 ⋆ v0) ⋆ cst ⊥) ⋆ (v1 ⋆ (cst strictSucc ⋆ v0)))

theorem scanC_apply (g R r n : Behavior) :
    app (app (app (app scanC g) R) r) n =
      app (app (app g n) (app R n)) ⊥ ⊔ app r (app strictSucc n) := by
  unfold scanC
  simp only [lam4_apply, Algebra.eval, eval_cst]
  change app (app (Algebra.denote .j) _) _ = _
  rw [j_apply]
  rfl

/-- PL6d: every limit of an r.e. set of finite elements has a closed SKJ realizer. -/
theorem enumerable_definable {σ : Ty} {d : σ.dom} (hd : IsEnumerable σ d) :
    ∃ t : Term, Realizes σ d (Algebra.denote t) := by
  classical
  obtain ⟨P, hre, hsound, hgen⟩ := hd
  have hpart : Nat.Partrec fun n => (Part.assert (P n) fun _ => Part.some ()).map fun _ => 0 :=
    Partrec.nat_iff.mp (Partrec.map hre (Computable.const 0).to₂)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hpart
  let g : Behavior := compile c
  let R : Behavior := (decode σ).1
  let F : Behavior := app (app scanC g) R
  let s : ℕ → Behavior := fun n => app (app (app g (num n)) (app R (num n))) ⊥
  have hs_pos {n : ℕ} (h : P n) : s n = app R (num n) := by
    have hm : (0 : ℕ) ∈ c.eval n := by
      rw [hc]
      exact (Part.mem_map_iff _).mpr ⟨(), (Part.mem_assert_iff).mpr ⟨h, Part.mem_some ()⟩, rfl⟩
    change app (app (app (compile c) (num n)) _) _ = _
    rw [compile_spec, natCode.val_of_mem hm]
    exact kB_apply _ _
  have hs_neg {n : ℕ} (h : ¬ P n) : s n = ⊥ := by
    have hnd : ¬ (c.eval n).Dom := by
      rw [hc]
      intro hdom
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨u, hu, _⟩ := (Part.mem_map_iff _).mp hv
      exact h (Part.mem_assert_iff.mp hu).1
    change app (app (app (compile c) (num n)) _) _ = _
    rw [compile_spec, natCode.val_of_not_dom hnd, bot_apply, bot_apply]
  have hF (r : Behavior) (n : ℕ) : app (app F r) (num n) = s n ⊔ app r (num (n + 1)) := by
    change app (app (app (app scanC g) R) r) (num n) = _
    rw [scanC_apply, strictSucc_num]
  -- every partial sum realizes a finite element below `d`
  have hsum : ∀ (t k : ℕ), ∃ e : σ.dom, e ≤ d ∧ Realizes σ e (app (unfold F t) (num k)) ∧
      ∀ i q, k ≤ i → i < k + t → P i → Coded σ i q → q ≤ e := by
    intro t
    induction t with
    | zero =>
        intro k
        refine ⟨dbot σ, dbot_le σ d, ?_, fun i q h1 h2 => by omega⟩
        change Realizes σ _ (app ⊥ _)
        rw [bot_apply]
        exact realizes_bot σ (dbot_le σ)
    | succ t ih =>
        intro k
        obtain ⟨e', he', hr', hup'⟩ := ih (k + 1)
        change ∃ e : σ.dom, e ≤ d ∧ Realizes σ e (app (app F (unfold F t)) (num k)) ∧ _
        rw [hF]
        by_cases hk : P k
        · obtain ⟨e0, hc0, hle0⟩ := hsound k hk
          obtain ⟨h, hl⟩ := exists_plub σ hle0 he'
          have hle := (plub_le σ (e := d) hl).mpr ⟨hle0, he'⟩
          have hup := (plub_le σ (e := h) hl).mp le_rfl
          refine ⟨h, hle, ?_, fun i q h1 h2 hPi hq => ?_⟩
          · rw [hs_pos hk]
            exact realizes_plub σ hl (decode_spec hc0).1 hr'
          · by_cases hik : i = k
            · subst hik
              rw [hq.unique hc0]
              exact hup.1
            · exact (hup' i q (by omega) (by omega) hPi hq).trans hup.2
        · refine ⟨e', he', ?_, fun i q h1 h2 hPi hq => ?_⟩
          · rw [hs_neg hk, bot_sup_eq]
            exact hr'
          · by_cases hik : i = k
            · subst hik
              exact absurd hPi hk
            · exact hup' i q (by omega) (by omega) hPi hq
  refine ⟨termOf (app (fixed F) (num 0)), ?_⟩
  rw [denote_termOf]
  refine realizes_limit σ (J := fun t => app (unfold F t) (num 0)) ?_ ?_ ?_
  · intro t
    obtain ⟨e, he, hr, _⟩ := hsum t 0
    exact ⟨e, he, hr⟩
  · intro q hq hqd
    obtain ⟨n, hPn, e0, hn, hqe⟩ := hgen q hq hqd
    obtain ⟨e, _, hr, hup⟩ := hsum (n + 1) 0
    exact ⟨n + 1, e, hqe.trans (hup n e0 (by omega) (by omega) hPn hn), hr⟩
  · intro G z
    have hbox (w : Behavior) :
        app (Algebra.comp G (box (num 0))) w = app G (app w (num 0)) := by
      rw [Observation.Behavior.comp_apply, box_apply]
    have := app_fixed_le_iff (Algebra.comp G (box (num 0))) F z
    simpa only [hbox] using this

/-- Plotkin's definition implies enumerability. -/
theorem IsComputable.isEnumerable {σ : Ty} {d : σ.dom} (hd : IsComputable σ d) :
    IsEnumerable σ d := by
  refine ⟨_, hd, fun n hn => hn, fun q hq hqd => ?_⟩
  obtain ⟨n, hn⟩ := exists_coded (finiteEl_iff_compact.mpr hq)
  exact ⟨n, ⟨q, hn, hqd⟩, q, hn, le_rfl⟩

/-- PL6: every computable element of Plotkin's model has a closed SKJ realizer. -/
theorem computable_definable {σ : Ty} {d : σ.dom} (hd : IsComputable σ d) :
    ∃ t : Term, Realizes σ d (Algebra.denote t) :=
  enumerable_definable hd.isEnumerable

/-- Finite elements are enumerable, by the singleton of any code. -/
theorem isEnumerable_of_compact {σ : Ty} {d : σ.dom} (hd : Compact d) : IsEnumerable σ d := by
  obtain ⟨n, hn⟩ := exists_coded (finiteEl_iff_compact.mpr hd)
  refine ⟨(· = n), ?_, ?_, fun q _ hqd => ⟨n, rfl, d, hn, hqd⟩⟩
  · exact ComputablePred.to_re
      ((ComputablePred.computable_iff.mpr ⟨fun m => decide (m = n),
        (Primrec.eq.comp Primrec.id (Primrec.const n)).decide.to_comp, by
          funext m; simp⟩))
  · rintro m rfl
    exact ⟨d, hn, le_rfl⟩

end Hstar.PlotkinNat
