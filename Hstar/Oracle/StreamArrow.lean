module

public import Hstar.Oracle.StreamWitness
public import Hstar.Oracle.TypeBound
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Hstar.Oracle.BitStreams
import Hstar.Oracle.ComplementMask
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ProjectiveStreams
import Hstar.Oracle.StreamAnalytic

/-! # A single arrow out of Baire space

The domain and codomain can both be fixed. Requiring a nonzero answer
on all natural number streams defines precisely the coanalytic stream
properties under completed substitutions. Even requiring identity on
every stream cannot be reduced to one program comparison.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Dependent
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)
local notation "K" => embed (Algebra.denote Term.k)
local notation "S" => embed (Algebra.denote Term.s)
local notation "SEMI" => embed Behavior.rawSemi
local infixl:80 " ⋅ " => app
local infixr:70 " ◆ " => comp
open StreamOrder MeasureTheory
open PartrecCompiler (num)
open Cut.OpenModel (hd tl push hd_pair tl_pair push_at pair_eq)
local notation "DIV" => embed Behavior.div
namespace Baire

def streams := Bound.equate checkLeft checkRight

theorem has (x : Completion) : streams.Has x ↔ ∃ s, Names (fun i => embed (num i)) s x := by
  rw [streams,Bound.equate_iff,check_iff]

def arrow (R : Completion → Prop) (f : Completion) := ∀ x, streams.Has x → R (f ⋅ x)

variable {α : Type} {a : α → Completion} {P : Set (ℕ → α)} {R : Completion → Prop}

def Represents (a : α → Completion) (P : Set (ℕ → α)) (R : Completion → Prop) :=
  ∃ q, ∀ s x, Names a s x → (s ∈ P ↔ arrow R (q ⋅ x))

theorem upper (h : Represents a P (· ≠ BOT)) : Solvable a Pᶜ := by
  obtain ⟨q,h⟩ := h
  refine ⟨push (checkLeft ◆ tl) (keep (q ◆ hd) tl),push (checkRight ◆ tl) BOT,?_⟩
  intro s x hx
  simp only [Set.mem_compl_iff,h s x hx,arrow,streams,Bound.equate_iff,not_forall,not_not,
    push_at,comp_apply,hd_pair,tl_pair,keep_apply,bot_apply,pair_eq,ne_eq,exists_prop]

section
variable [TopologicalSpace α] [DiscreteTopology α]

/-- A continuous enumeration of the exceptions yields one test. Guess
the index stream and look for any mismatch with the enumerated value. -/
theorem lower (ha : Separated a) (i : R I) (b : ¬ R BOT)
    (h : AnalyticSet Pᶜ) : Represents a P R := by
  rw [AnalyticSet] at h
  rcases h with e|⟨F,c,e⟩
  · refine ⟨K ⋅ (K ⋅ I),fun s x _ => iff_of_true ?_ ?_⟩
    · by_contra k
      exact Set.notMem_empty s (e ▸ (show s ∈ Pᶜ from k))
    intro y _
    rwa [k_apply,k_apply]
  let U : Set (ℕ → α × ℕ) := {z | (fun j => (z j).1) ≠ F (fun j => (z j).2)}
  have o : IsOpen U := isOpen_ne_fun
    (continuous_pi fun j => continuous_fst.comp (continuous_apply j))
    (c.comp (continuous_pi fun j => continuous_snd.comp (continuous_apply j)))
  obtain ⟨m,k⟩ := select_open ha.withNat o
  refine ⟨Horn.curryConsumer ⋅ (m ◆ zipProgram),fun s x hx => ?_⟩
  constructor
  · rintro yes y hy
    obtain ⟨t,ht⟩ := (has y).mp hy
    have z : (fun j => (s j,t j)) ∈ U := by
      change s ≠ F t
      intro eq
      exact (show s ∈ Pᶜ by rw [← e]; exact ⟨t,eq.symm⟩) yes
    rwa [Horn.curry_at,comp_apply,(k _ _ (zip_at hx ht)).1 z]
  intro yes
  by_contra n
  have l : s ∈ Pᶜ := n
  rw [← e] at l
  obtain ⟨t,rfl⟩ := l
  have ht := names_table (fun j => embed (num j)) t
  have z : (fun j => (F t j,t j)) ∉ U := fun ne => ne rfl
  have w := yes _ ((has _).mpr ⟨_,ht⟩)
  rw [Horn.curry_at,comp_apply,(k _ _ (zip_at hx ht)).2 z] at w
  exact b w

theorem live_iff [PolishSpace α] (ha : Separated a) :
    Represents a P (· ≠ BOT) ↔ AnalyticSet Pᶜ :=
  ⟨fun h => (upper h).analytic,lower ha bot_ne_id.symm (fun h => h rfl)⟩

end

theorem no_bound (i : R I) (b : ¬ R BOT) (D : Bound) :
    ¬∀ f, D.Has f ↔ arrow R f := by
  intro m
  let mspace := PiNat.metricSpaceOfDiscreteUniformity (E := fun _ => Bool) (fun _ => rfl)
  have a : AnalyticSet (recurringᶜ)ᶜ := by
    rw [compl_compl]
    obtain ⟨U,h,e⟩ := recurring_isGδ.eq_iInter_nat
    rw [e]
    apply AnalyticSet.iInter
    intro n
    simpa only [Set.image_id] using (h n).analyticSet_image continuous_id
  obtain ⟨q,h⟩ := lower bit_separated i b a
  apply finite_not_expresses
  refine ⟨D.lower ◆ q,D.upper ◆ q,fun s x hx => ?_⟩
  rw [comp_apply,comp_apply,h s x hx,← m]
  rfl

theorem no_source (A : Source) : ¬∀ x, A.Has x ↔ streams.Has x := by
  intro h
  apply no_bound (R := (· = I)) rfl (fun k => bot_ne_id k)
    (Bound.equate A.observe (K ⋅ (A.observe ⋅ (K ⋅ I))))
  intro f
  simp only [Bound.equate_iff,k_apply,A.eq_iff,h,arrow]

theorem live_check (f : Completion) : arrow (· ≠ BOT) f ↔
    Reflection.NoRoot ((Bound.mk TOP (K ⋅ DIV)).challenge streams f) := by
  rw [Bound.challenge_iff]
  simp only [arrow,Bound.Has,Bound.atIndex,top_apply,k_apply]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    (Reflection.Complement.div_top _).symm.trans
      ⟨fun h => h.ge,fun h => le_antisymm (le_embed_top _) h⟩

end Baire
end Dependent
end Hstar.Observation.Completion
