module

public import Hstar.Plotkin.Flat
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option

/-!
# Plotkin's model is algebraic

Truncating flat codes at depth `k` induces a finite projection at every type.
Every element is the supremum of its projections, and the compact elements are
exactly the finite elements of `PlotkinFlat.FiniteEl` (Plotkin's Lemma 4.4).
-/

@[expose] public noncomputable section

namespace Hstar.PlotkinFlat

open OmegaCompletePartialOrder Ty

/-! ## Application and suprema -/

theorem ap_ωSup_le {a b : Ty} (f : (arr a b).dom) (c : Chain a.dom) (z : b.dom)
    (h : ∀ i, ap f (c i) ≤ z) : ap f (ωSup c) ≤ z := by
  let F : a.dom →𝒄 b.dom := f
  change F (ωSup c) ≤ z
  rw [show F (ωSup c) = _ from F.map_ωSup' c]
  exact ωSup_le _ _ h

/-- Evaluation at a point, as a monotone map. -/
def evalAt {a b : Ty} (x : a.dom) : (arr a b).dom →o b.dom :=
  ⟨fun f => ap f x, fun _ _ h => le_arr.mp h x⟩

theorem ap_ωSup_fun {a b : Ty} (c : Chain (arr a b).dom) (x : a.dom) :
    ap (ωSup c) x = ωSup (c.map (evalAt x)) := rfl

theorem ap_ωSup_fun_le {a b : Ty} (c : Chain (arr a b).dom) (x : a.dom) (z : b.dom)
    (h : ∀ i, ap (c i) x ≤ z) : ap (ωSup c) x ≤ z := by
  rw [ap_ωSup_fun]
  exact ωSup_le _ _ h

theorem ap_le_ωSup_fun {a b : Ty} (c : Chain (arr a b).dom) (x : a.dom) (i : ℕ) :
    ap (c i) x ≤ ap (ωSup c) x :=
  le_arr.mp (le_ωSup c i) x

/-- A monotone function preserving chain suprema, as an element of the model. -/
def mkC {a b : Ty} (g : a.dom → b.dom) (hm : Monotone g)
    (hc : ∀ (c : Chain a.dom) (z : b.dom), (∀ i, g (c i) ≤ z) → g (ωSup c) ≤ z) :
    (arr a b).dom :=
  (show a.dom →𝒄 b.dom from
    { toFun := g
      monotone' := hm
      map_ωSup' := fun c => le_antisymm (hc c _ fun i => le_ωSup (c.map ⟨g, hm⟩) i)
        (ωSup_le _ _ fun i => hm (le_ωSup c i)) })

@[simp] theorem ap_mkC {a b : Ty} (g : a.dom → b.dom) (hm : Monotone g) (hc) (x : a.dom) :
    ap (mkC g hm hc) x = g x := rfl

theorem ext_arr {a b : Ty} {f g : (arr a b).dom} (h : ∀ x, ap f x = ap g x) : f = g :=
  le_antisymm (le_arr.mpr fun x => (h x).le) (le_arr.mpr fun x => (h x).ge)

/-! ## Projections -/

/-- Truncation of flat codes at depth `k`. -/
def truncFun (k : ℕ) (d : Part Term) : Part Term :=
  d.bind fun t => if depth t < k then Part.some t else Part.none

theorem mem_truncFun {k : ℕ} {v : Term} {d : Part Term} :
    v ∈ truncFun k d ↔ v ∈ d ∧ depth v < k := by
  simp only [truncFun, Part.mem_bind_iff]
  constructor
  · rintro ⟨n, hn, hv⟩
    split_ifs at hv with hlt
    · obtain rfl := Part.mem_some_iff.mp hv
      exact ⟨hn, hlt⟩
    · exact absurd hv (Part.notMem_none v)
  · rintro ⟨hv, hlt⟩
    exact ⟨v, hv, by simp [hlt]⟩

/-- Truncation, as a continuous map. -/
def trunc (k : ℕ) : Part Term →𝒄 Part Term where
  toFun := truncFun k
  monotone' := fun _ _ h v hv =>
    mem_truncFun.mpr ⟨h _ (mem_truncFun.mp hv).1, (mem_truncFun.mp hv).2⟩
  map_ωSup' := fun c => by
    have hm : Monotone (truncFun k) := fun _ _ h v hv =>
      mem_truncFun.mpr ⟨h _ (mem_truncFun.mp hv).1, (mem_truncFun.mp hv).2⟩
    refine le_antisymm ?_ (ωSup_le _ _ fun i => hm (le_ωSup c i))
    intro v hv
    obtain ⟨hs, hlt⟩ := mem_truncFun.mp hv
    obtain ⟨i, hi⟩ := (Part.mem_ωSup v c).mp hs
    have hvi : v ∈ c i := by
      rw [← show Part.some v = c i from hi]
      exact Part.mem_some v
    exact le_ωSup (c.map ⟨truncFun k, hm⟩) i v (mem_truncFun.mpr ⟨hvi, hlt⟩)

/-- Conjugation of a function by two continuous maps. -/
def arrMap {a b : Ty} (A : a.dom →𝒄 a.dom) (B : b.dom →𝒄 b.dom) :
    (arr a b).dom →𝒄 (arr a b).dom :=
  let g : (arr a b).dom → (arr a b).dom := fun f =>
    (show a.dom →𝒄 b.dom from B.comp ((show a.dom →𝒄 b.dom from f).comp A))
  have hm : Monotone g := fun f f' h => le_arr.mpr fun x => B.monotone (le_arr.mp h (A x))
  { toFun := g
    monotone' := hm
    map_ωSup' := fun c => by
      refine le_antisymm (le_arr.mpr fun x => ?_) (ωSup_le _ _ fun i => hm (le_ωSup c i))
      change B (ap (ωSup c) (A x)) ≤ _
      rw [ap_ωSup_fun]
      rw [show B (ωSup (c.map (evalAt (A x)))) = _ from B.map_ωSup' _]
      refine ωSup_le _ _ fun i => ?_
      exact ap_le_ωSup_fun (c.map ⟨g, hm⟩) x i }

theorem ap_arrMap {a b : Ty} (A : a.dom →𝒄 a.dom) (B : b.dom →𝒄 b.dom)
    (f : (arr a b).dom) (x : a.dom) : ap (arrMap A B f) x = B (ap f (A x)) := rfl

/-- The map induced at each type by a map on the flat codes. -/
def pmap (g : Part Term →𝒄 Part Term) : (σ : Ty) → (σ.dom →𝒄 σ.dom)
  | .o => ContinuousHom.id
  | .iota => g
  | .arr a b => arrMap (pmap g a) (pmap g b)

/-- The `k`th finite projection. -/
abbrev proj (k : ℕ) (σ : Ty) : σ.dom →𝒄 σ.dom := pmap (trunc k) σ

theorem ap_proj {a b : Ty} (k : ℕ) (f : (arr a b).dom) (x : a.dom) :
    ap (proj k (arr a b) f) x = proj k b (ap f (proj k a x)) := rfl

theorem pmap_id : ∀ (σ : Ty) (d : σ.dom), pmap ContinuousHom.id σ d = d
  | .o, _ => rfl
  | .iota, _ => rfl
  | .arr a b, f => ext_arr fun x => by
      change pmap _ b (ap f (pmap _ a x)) = ap f x
      rw [pmap_id a, pmap_id b]

theorem proj_le (k : ℕ) : ∀ (σ : Ty) (d : σ.dom), proj k σ d ≤ d
  | .o, _ => le_rfl
  | .iota, _ => fun _ hv => (mem_truncFun.mp hv).1
  | .arr a b, f => le_arr.mpr fun x => by
      rw [ap_proj]
      exact (proj_le k b _).trans (ap_mono f (proj_le k a x))

theorem proj_mono {k m : ℕ} (hkm : k ≤ m) : ∀ (σ : Ty) (d : σ.dom), proj k σ d ≤ proj m σ d
  | .o, _ => le_rfl
  | .iota, _ => fun v hv => mem_truncFun.mpr
      ⟨(mem_truncFun.mp hv).1, lt_of_lt_of_le (mem_truncFun.mp hv).2 hkm⟩
  | .arr a b, f => le_arr.mpr fun x => by
      rw [ap_proj, ap_proj]
      exact ((proj k b).monotone (ap_mono f (proj_mono hkm a x))).trans (proj_mono hkm b _)

theorem proj_idem (k : ℕ) : ∀ (σ : Ty) (d : σ.dom), proj k σ (proj k σ d) = proj k σ d
  | .o, _ => rfl
  | .iota, d => by
      apply le_antisymm (proj_le k .iota _)
      intro v hv
      exact mem_truncFun.mpr ⟨hv, (mem_truncFun.mp hv).2⟩
  | .arr a b, f => ext_arr fun x => by
      rw [ap_proj, ap_proj, proj_idem k a, proj_idem k b]
      rfl

/-- The chain of projections of an element. -/
def approx (σ : Ty) (d : σ.dom) : Chain σ.dom :=
  ⟨fun k => proj k σ d, fun _ _ h => proj_mono h σ d⟩

/-- An element lies below any upper bound of its projections. -/
theorem le_of_proj_le : ∀ (σ : Ty) {d e : σ.dom}, (∀ k, proj k σ d ≤ e) → d ≤ e
  | .o, _, _, h => h 0
  | .iota, d, e, h => fun v hv => h (depth v + 1) v (mem_truncFun.mpr ⟨hv, Nat.lt_succ_self _⟩)
  | .arr a b, f, e, h => le_arr.mpr fun x => by
      have hx : x ≤ ωSup (approx a x) :=
        le_of_proj_le a fun k => le_ωSup (approx a x) k
      refine (ap_mono f hx).trans (ap_ωSup_le f _ _ fun i => ?_)
      refine le_of_proj_le b fun j => ?_
      have hstep : proj j b (ap f (proj i a x)) ≤
          proj (max i j) b (ap f (proj (max i j) a x)) :=
        (proj_mono (le_max_right i j) b _).trans
          ((proj _ b).monotone (ap_mono f (proj_mono (le_max_left i j) a x)))
      exact hstep.trans (le_arr.mp (h (max i j)) x)

theorem le_ωSup_approx (σ : Ty) (d : σ.dom) : d ≤ ωSup (approx σ d) :=
  le_of_proj_le σ fun k => le_ωSup (approx σ d) k

/-- Each projection has finite range. -/
theorem finite_range_proj (k : ℕ) : ∀ σ : Ty, (Set.range (proj k σ)).Finite
  | .o => by
      have : Finite (Part Bool) := Finite.of_equiv _ Part.equivOption.symm
      exact Set.toFinite (Set.range (proj k .o) : Set (Part Bool))
  | .iota => by
      refine (((List.finite_toSet (termsBelow k)).image
        (Part.some : Term → Part Term)).insert Part.none).subset ?_
      rintro _ ⟨d, rfl⟩
      change truncFun k d ∈ _
      by_cases hd : (truncFun k d).Dom
      · refine Or.inr ⟨(truncFun k d).get hd, ?_, (Part.eq_some_iff.mpr (Part.get_mem hd)).symm⟩
        exact mem_termsBelow.mpr (mem_truncFun.mp (Part.get_mem hd)).2
      · exact Or.inl (Part.eq_none_iff'.mpr hd)
  | .arr a b => by
      have hA := (finite_range_proj k a).to_subtype
      have hB := (finite_range_proj k b).to_subtype
      let Φ : Set.range (proj k (arr a b)) →
          (Set.range (proj k a) → Set.range (proj k b)) := fun f p =>
        ⟨ap f.1 p.1, by
          obtain ⟨g, hg⟩ := f.2
          rw [← hg, ap_proj]
          exact ⟨_, rfl⟩⟩
      have hΦ : Function.Injective Φ := by
        rintro ⟨f, g, rfl⟩ ⟨f', g', rfl⟩ h
        apply Subtype.ext
        apply ext_arr
        intro x
        have hx := congrArg Subtype.val (congrFun h ⟨proj k a x, x, rfl⟩)
        change ap (proj k _ g) (proj k a x) = ap (proj k _ g') (proj k a x) at hx
        rw [ap_proj, ap_proj, proj_idem] at hx
        rw [ap_proj, ap_proj]
        exact hx
      have : Finite (Set.range (proj k (arr a b))) := Finite.of_injective Φ hΦ
      exact Set.toFinite _

/-! ## Compact elements -/

/-- `d` is compact: it lies below a term of any chain whose supremum it lies below. -/
def Compact {σ : Ty} (d : σ.dom) : Prop :=
  ∀ c : Chain σ.dom, d ≤ ωSup c → ∃ i, d ≤ c i

theorem compact_proj (k : ℕ) (σ : Ty) (d : σ.dom) : Compact (proj k σ d) := by
  intro c hc
  let P := proj k σ
  have hT : (Set.range fun j => P (c j)).Finite :=
    (finite_range_proj k σ).subset (by rintro _ ⟨j, rfl⟩; exact ⟨c j, rfl⟩)
  have := hT.to_subtype
  choose idx hidx using fun t : Set.range (fun j => P (c j)) => t.2
  cases nonempty_fintype (Set.range fun j => P (c j))
  let N := Finset.univ.sup idx
  have hN (t : Set.range fun j => P (c j)) : idx t ≤ N :=
    Finset.le_sup (f := idx) (Finset.mem_univ t)
  have hall (j : ℕ) : P (c j) ≤ P (c N) := by
    have hj : P (c (idx ⟨P (c j), j, rfl⟩)) = P (c j) := hidx ⟨P (c j), j, rfl⟩
    exact hj.symm.le.trans (P.monotone (c.monotone (hN _)))
  refine ⟨N, ?_⟩
  have h1 : P (P d) ≤ P (ωSup c) := P.monotone hc
  rw [show P (P d) = P d from proj_idem k σ d,
    show P (ωSup c) = _ from P.map_ωSup' c] at h1
  exact (h1.trans (ωSup_le _ _ hall)).trans (proj_le k σ _)

/-! ## The least element and bounded joins -/

def dbot : (σ : Ty) → σ.dom
  | .o => (Part.none : Part Bool)
  | .iota => (Part.none : Part Term)
  | .arr a b => Ty.const a (dbot b)

theorem dbot_le : ∀ (σ : Ty) (d : σ.dom), dbot σ ≤ d
  | .o, _ => fun v hv => absurd hv (Part.notMem_none v)
  | .iota, _ => fun v hv => absurd hv (Part.notMem_none v)
  | .arr _ b, f => le_arr.mpr fun x => dbot_le b (ap f x)

theorem part_bounded_lub {α : Type} {f g k : Part α} (hf : f ≤ k) (hg : g ≤ k) :
    ∃ h, IsLUB ({f, g} : Set (Part α)) h := by
  by_cases hd : f.Dom
  · refine ⟨f, ⟨?_, fun z hz => hz (Set.mem_insert _ _)⟩⟩
    rintro x (rfl | rfl)
    · exact le_rfl
    · intro v hv
      rw [Part.mem_unique (hg _ hv) (hf _ (Part.get_mem hd))]
      exact Part.get_mem hd
  · refine ⟨g, ⟨?_, fun z hz => hz (Set.mem_insert_of_mem _ rfl)⟩⟩
    rintro x (rfl | rfl)
    · exact fun v hv => absurd (Part.dom_iff_mem.mpr ⟨v, hv⟩) hd
    · exact le_rfl

/-- Pointwise least upper bounds of two functions form a continuous function. -/
theorem plub_of_pointwise {a b : Ty} {f g : (arr a b).dom}
    (hex : ∀ x, ∃ h, PLub b (ap f x) (ap g x) h) : ∃ h, PLub (arr a b) f g h := by
  choose H hH using hex
  have hle (x : a.dom) : ap f x ≤ H x ∧ ap g x ≤ H x := (plub_le b (hH x)).mp le_rfl
  have hm : Monotone H := fun x y hxy => (plub_le b (hH x)).mpr
    ⟨(ap_mono f hxy).trans (hle y).1, (ap_mono g hxy).trans (hle y).2⟩
  exact ⟨mkC H hm fun c z hz => (plub_le b (hH _)).mpr
    ⟨ap_ωSup_le f c z fun i => (hle _).1.trans (hz i),
      ap_ωSup_le g c z fun i => (hle _).2.trans (hz i)⟩, fun x => hH x⟩

/-- Bounded pairs have pointwise least upper bounds. -/
theorem exists_plub : ∀ (σ : Ty) {f g k : σ.dom}, f ≤ k → g ≤ k → ∃ h, PLub σ f g h
  | .o, _, _, _, hf, hg => part_bounded_lub (α := Bool) hf hg
  | .iota, _, _, _, hf, hg => part_bounded_lub (α := Term) hf hg
  | .arr _ b, _, _, _, hf, hg => plub_of_pointwise fun x =>
      exists_plub b (le_arr.mp hf x) (le_arr.mp hg x)

/-! ## Compact elements are finite -/

open Classical in
/-- The step function `p => q`, for compact `p`. -/
def stepEl {a b : Ty} (p : a.dom) (q : b.dom) (hp : Compact p) : (arr a b).dom :=
  mkC (fun x => if p ≤ x then q else dbot b)
    (fun x y hxy => by
      by_cases hx : p ≤ x
      · simp [hx, hx.trans hxy]
      · simp only [hx, ite_false]
        exact dbot_le b _)
    (fun c z hz => by
      by_cases hs : p ≤ ωSup c
      · obtain ⟨i, hi⟩ := hp c hs
        have := hz i
        simp only [hi, ite_true] at this
        simpa [hs] using this
      · simp only [hs, ite_false]
        exact dbot_le b z)

open Classical in
theorem stepEl_of_le {a b : Ty} {p x : a.dom} (q : b.dom) (hp : Compact p) (h : p ≤ x) :
    ap (stepEl p q hp) x = q := by
  change (if p ≤ x then q else dbot b) = q
  simp [h]

open Classical in
theorem stepEl_of_not_le {a b : Ty} {p x : a.dom} (q : b.dom) (hp : Compact p) (h : ¬ p ≤ x) :
    ap (stepEl p q hp) x = dbot b := by
  change (if p ≤ x then q else dbot b) = dbot b
  simp [h]

theorem finiteEl_step {a b : Ty} {p : a.dom} {q : b.dom} (hp : Compact p)
    (hfp : FiniteEl a p) (hfq : FiniteEl b q) : FiniteEl (arr a b) (stepEl p q hp) :=
  .step hfp hfq (fun _ h => stepEl_of_le q hp h)
    (fun _ h y => by
      rw [stepEl_of_not_le q hp h]
      exact dbot_le b y)

theorem compact_dbot (σ : Ty) : Compact (dbot σ) := fun _ _ => ⟨0, dbot_le σ _⟩

theorem finiteEl_dbot : ∀ σ : Ty, FiniteEl σ (dbot σ)
  | .o => .bool _
  | .iota => .code _
  | .arr a b => .step (finiteEl_dbot a) (finiteEl_dbot b) (fun _ _ => rfl)
      (fun _ _ y => dbot_le b y)

/-- Every projection is a finite element. -/
theorem finiteEl_proj (k : ℕ) : ∀ (σ : Ty) (d : σ.dom), FiniteEl σ (proj k σ d)
  | .o, d => .bool d
  | .iota, d => .code _
  | .arr a b, d => by
      classical
      set f := proj k (arr a b) d with hf
      have hff (x : a.dom) : ap f x = proj k b (ap f (proj k a x)) := by
        have := congrArg (fun z => ap z x) (proj_idem k (arr a b) d)
        exact this.symm
      have hcover (S : Finset a.dom) (hS : ∀ p ∈ S, p ∈ Set.range (proj k a)) :
          ∃ h, FiniteEl (arr a b) h ∧ h ≤ f ∧ ∀ p ∈ S, ap f p ≤ ap h p := by
        induction S using Finset.induction_on with
        | empty =>
            exact ⟨dbot _, finiteEl_dbot _, dbot_le _ _, by simp⟩
        | insert p S _ ih =>
            obtain ⟨h, hfin, hle, hcov⟩ := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
            obtain ⟨p0, hp0⟩ := hS p (Finset.mem_insert_self p S)
            have hcp : Compact p := hp0 ▸ compact_proj k a p0
            have hfp : FiniteEl a p := hp0 ▸ finiteEl_proj k a p0
            have hfq : FiniteEl b (ap f p) := by
              rw [hff p]
              exact finiteEl_proj k b _
            have hsle : stepEl p (ap f p) hcp ≤ f := le_arr.mpr fun x => by
              by_cases hx : p ≤ x
              · rw [stepEl_of_le _ hcp hx]
                exact ap_mono f hx
              · rw [stepEl_of_not_le _ hcp hx]
                exact dbot_le b _
            obtain ⟨h', hl⟩ := exists_plub (arr a b) hle hsle
            obtain ⟨h1, h2⟩ := (plub_le (arr a b) hl).mp le_rfl
            refine ⟨h', .join hfin (finiteEl_step hcp hfp hfq) hl,
              (plub_le (arr a b) hl).mpr ⟨hle, hsle⟩, ?_⟩
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq
            · have := le_arr.mp h2 q
              rwa [stepEl_of_le _ hcp le_rfl] at this
            · exact (hcov q hq).trans (le_arr.mp h1 q)
      obtain ⟨h, hfin, hle, hcov⟩ := hcover (finite_range_proj k a).toFinset
        fun p hp => (Set.Finite.mem_toFinset _).mp hp
      have heq : h = f := le_antisymm hle (le_arr.mpr fun x => by
        rw [hff x]
        refine (proj_le k b _).trans ((hcov _ ?_).trans (ap_mono h (proj_le k a x)))
        exact (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩)
      exact heq ▸ hfin

theorem compact_part {α : Type} (d : Part α) (c : Chain (Part α)) (h : d ≤ ωSup c) :
    ∃ i, d ≤ c i := by
  by_cases hd : d.Dom
  · obtain ⟨i, hi⟩ := (Part.mem_ωSup _ c).mp (h _ (Part.get_mem hd))
    refine ⟨i, fun v hv => ?_⟩
    rw [← show Part.some (d.get hd) = c i from hi, Part.mem_unique hv (Part.get_mem hd)]
    exact Part.mem_some _
  · exact ⟨0, fun v hv => absurd (Part.dom_iff_mem.mpr ⟨v, hv⟩) hd⟩

/-- Finite elements are compact. -/
theorem FiniteEl.compact {σ : Ty} {d : σ.dom} (hd : FiniteEl σ d) : Compact d := by
  induction hd with
  | bool d => exact compact_part d
  | code d => exact compact_part d
  | @step a b p q h _ _ hup hlow _ ihq =>
      intro c hc
      have hq : q ≤ ap (ωSup c) p := by
        have := le_arr.mp hc p
        rwa [hup p le_rfl] at this
      rw [ap_ωSup_fun] at hq
      obtain ⟨i, hi⟩ := ihq _ hq
      refine ⟨i, le_arr.mpr fun x => ?_⟩
      by_cases hx : p ≤ x
      · rw [hup x hx]
        exact le_trans hi (ap_mono (c i) hx)
      · exact hlow x hx _
  | @join a b f g h _ _ hl ihf ihg =>
      intro c hc
      obtain ⟨h1, h2⟩ := (plub_le (arr a b) hl).mp hc
      obtain ⟨i, hi⟩ := ihf c h1
      obtain ⟨j, hj⟩ := ihg c h2
      exact ⟨max i j, (plub_le (arr a b) hl).mpr
        ⟨hi.trans (c.monotone (le_max_left i j)), hj.trans (c.monotone (le_max_right i j))⟩⟩

/-- Plotkin's Lemma 4.4: the finite elements are exactly the compact ones. -/
theorem finiteEl_iff_compact {σ : Ty} {d : σ.dom} : FiniteEl σ d ↔ Compact d := by
  refine ⟨FiniteEl.compact, fun hd => ?_⟩
  obtain ⟨k, hk⟩ := hd (approx σ d) (le_ωSup_approx σ d)
  have heq : proj k σ d = d := le_antisymm (proj_le k σ d) hk
  exact heq ▸ finiteEl_proj k σ d

end Hstar.PlotkinFlat
