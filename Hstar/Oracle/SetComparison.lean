module

public import Hstar.Oracle.KernelPower
import Hstar.Oracle.PairedVerdicts
import Hstar.Oracle.Profile
import Hstar.Oracle.Callback
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder

/-! # What does one comparison on sets express?

On the canonical zero-set names a comparison expresses exactly a countable
conjunction of implications between conjunctions of membership requirements.
Either side of a clause may also be false. Arbitrary families of clauses
give completed witnesses.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Kernel

open PartrecCompiler (num eqC eq_num)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "DIV" => embed Behavior.div

/-- A row either fails always or requires every member of a fixed set. -/
def Row (p : Set ℕ → Prop) := (∀ s, ¬ p s) ∨ ∃ a, ∀ s, p s ↔ a ⊆ s

def Presented (p : Set ℕ → Prop) :=
  ∃ a b : ℕ → Set ℕ → Prop, (∀ i, Row (a i)) ∧ (∀ i, Row (b i)) ∧
    ∀ s, p s ↔ ∀ i, a i s → b i s

def ComparableFamily (p : Set ℕ → Prop) :=
  ∃ f g, ∀ s, p s ↔ app f (reprSet s) ≤ app g (reprSet s)

/-- Projecting arbitrary inputs removes dependence on their spelling. -/
theorem row_test (f : Completion) : Row (fun s => app f (reprSet s) = BOT) := by
  let v := fun p : ℕ → Prop => app f (reprSet {n | p n}) = BOT
  have test : Cut.Verdict (app K (comp f project)) v := by
    intro x
    rw [Cut.act, k_apply, comp_apply, ← repr_extent]
    rfl
  rcases (Cut.verdict_iff v).mp ⟨_, test⟩ with h|⟨t,h⟩
  · exact .inl fun s => h (· ∈ s)
  exact .inr ⟨{n | t n}, fun s => (h (· ∈ s)).trans ⟨fun hp n hn => hp n hn, fun hp n => @hp n⟩⟩

theorem Row.test {p : Set ℕ → Prop} (h : Row p) :
    ∃ f, ∀ s, app f (reprSet s) = BOT ↔ p s := by
  rcases h with h|⟨t,h⟩
  · refine ⟨TOP, fun s => iff_of_false ?_ (h s)⟩
    rw [top_apply]
    exact fun e => Behavior.bot_ne_top (embedding.injective e.symm)
  refine ⟨app (Cut.requireRows (· ∈ t)) BOT, fun s => ?_⟩
  have ht := Cut.verdict_requireRows (· ∈ t) (reprSet s)
  rw [Cut.act, Cut.requireRows, k_apply] at ht
  rw [Cut.requireRows, k_apply, ht, h]
  change (∀ n, n ∈ t → n ∈ extent (reprSet s)) ↔ _
  rw [extent_repr]
  exact ⟨fun hp n hn => hp n hn, fun hp n => @hp n⟩

/-- Finite failure tests suffice even at completed values. -/
private theorem le_iff_tests (x y : Completion) :
    x ≤ y ↔ ∀ n, app (embed (Profile.val n)) y = BOT → app (embed (Profile.val n)) x = BOT := by
  refine ⟨fun h _ hz => le_antisymm ((app_mono le_rfl h).trans_eq hz) (embed_bot_le _), ?_⟩
  intro h
  rw [← annihilator_apply_eq_bot, ← iSup_embed_below (annihilator y), iSup_app_left]
  refine le_antisymm (iSup_le fun u => ?_) (embed_bot_le _)
  obtain ⟨n, e⟩ := Profile.onto u.val
  rw [← e]
  exact (h n (le_annihilator_iff.mp (e.symm ▸ u.property))).le

/-- Pack a sequence of programs into a single program with a shared input. -/
def pack (f : ℕ → Completion) :=
  ⨆ i, comp (app C (embed (Behavior.app eqC (num i)))) (f i)

theorem pack_at (f : ℕ → Completion) (x : Completion) (i : ℕ) :
    app (app (pack f) x) (embed (num i)) = app (f i) x := by
  rw [pack, iSup_app_left, iSup_app_left]
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i ?_)
  · rw [comp_apply, tran_apply, app_embed, eq_num]
    split
    · subst j
      exact (identity_apply _).le
    rw [bot_apply]
    exact embed_bot_le _
  rw [comp_apply, tran_apply, app_embed, eq_num, ite_eq_left rfl]
  exact (identity_apply _).ge

theorem pack_le_iff (f g : ℕ → Completion) (x : Completion) :
    app (pack f) x ≤ app (pack g) x ↔ ∀ i, app (f i) x ≤ app (g i) x := by
  constructor
  · intro h i
    simpa only [pack_at] using app_mono h (le_refl (embed (num i)))
  intro h
  simp only [pack, iSup_app_left, comp_apply]
  exact iSup_mono fun i => app_mono le_rfl (h i)

/-- At any representation of any carrier, order amounts to countably
many implications between zero tests. The same argument is shared by
all tests, and packing proves the converse without a coding hypothesis. -/
theorem comparison_iff_tests {α : Type*} (name : α → Completion) (p : α → Prop) :
    (∃ f g, ∀ s, p s ↔ app f (name s) ≤ app g (name s)) ↔
    ∃ a b : ℕ → Completion, ∀ s, p s ↔
      ∀ i, app (a i) (name s) = BOT → app (b i) (name s) = BOT := by
  constructor
  · rintro ⟨f, g, h⟩
    let row := fun a i => comp (embed (Profile.val i)) a
    refine ⟨row g, row f, fun s => ?_⟩
    simp only [h, le_iff_tests, row, comp_apply]
  rintro ⟨a,b,h⟩
  refine ⟨pack b, pack (fun i => comp DIV (a i)), fun s => ?_⟩
  simp only [h, pack_le_iff, comp_apply, implies]

theorem ComparableFamily.presented {p : Set ℕ → Prop} (h : ComparableFamily p) : Presented p := by
  obtain ⟨f,g,h⟩ := (comparison_iff_tests reprSet p).mp h
  exact ⟨_, _, fun i => row_test (f i), fun i => row_test (g i), h⟩

theorem Presented.comparable {p : Set ℕ → Prop} (h : Presented p) : ComparableFamily p := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  choose f hf using fun i => (ha i).test
  choose g hg using fun i => (hb i).test
  apply (comparison_iff_tests reprSet p).mpr
  exact ⟨f,g, fun s => by simp only [h, hf, hg]⟩

theorem comparable_iff (p : Set ℕ → Prop) : ComparableFamily p ↔ Presented p :=
  ⟨ComparableFamily.presented, Presented.comparable⟩

/-- An arbitrary representative can be normalized before running a comparison. -/
theorem comparable_iff_raw (p : Set ℕ → Prop) :
    ComparableFamily p ↔ ∃ f g, ∀ x, p (extent x) ↔ app f x ≤ app g x := by
  constructor
  · rintro ⟨f,g,h⟩
    refine ⟨comp f project, comp g project, fun x => ?_⟩
    rw [h, repr_extent, comp_apply, comp_apply]
  rintro ⟨f,g,h⟩
  exact ⟨f,g, fun s => by simpa only [extent_repr] using h (reprSet s)⟩

theorem Row.intersections {p : Set ℕ → Prop} (h : Row p) {ι : Type*} [Nonempty ι]
    (s : ι → Set ℕ) : p (⋂ i, s i) ↔ ∀ i, p (s i) := by
  rcases h with h|⟨t,h⟩
  · exact iff_of_false (h _) fun hp => ‹Nonempty ι›.elim fun i => h _ (hp i)
  simp only [h, Set.subset_iInter_iff]

/-- Every nonempty family of solutions has a least common lower bound
which is itself a solution. -/
theorem ComparableFamily.intersections {p : Set ℕ → Prop} (h : ComparableFamily p)
    {ι : Type*} [Nonempty ι] (s : ι → Set ℕ) (hs : ∀ i, p (s i)) : p (⋂ i, s i) := by
  obtain ⟨a,b,ha,hb,e⟩ := h.presented
  exact (e _).mpr fun n hn => ((hb n).intersections s).mpr fun i =>
    (e _).mp (hs i) n (((ha n).intersections s).mp hn i)

/-- Even disjunction of two positive membership tests is impossible. -/
theorem no_comparable_or : ¬ ComparableFamily (fun s => 0 ∈ s ∨ 1 ∈ s) := by
  intro h
  let s : Bool → Set ℕ := fun b => if b then {0} else {1}
  have hh := h.intersections s (by intro i; cases i <;> simp [s])
  rcases hh with hh|hh
  · have := Set.mem_iInter.mp hh false
    simp [s] at this
  have := Set.mem_iInter.mp hh true
  simp [s] at this

end Hstar.Observation.Completion.Kernel
