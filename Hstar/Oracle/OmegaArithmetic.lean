module

public import Hstar.Oracle.OmegaIterationFact
public import Hstar.Oracle.KernelPower
import Hstar.Oracle.CompletedOrder

/-! # Coded models using only sets of numbers

When one model contains the program coding another, it contains a single
set of numbers enumerating the entire smaller arithmetic domain. Along
a tower, every parameter also belongs to a lower such coded model.
-/

@[expose] public section
namespace Hstar.Power.Omega

/-- Row `i` of a set of numbers `u` uses the usual pairing of natural numbers. -/
def columns (u : ℕ → Prop) : Domain := fun X => ∃ i, (fun n => u (Nat.pair i n)) = X

def relation (r : ℕ → ℕ → Prop) (n : ℕ) := r n.unpair.1 n.unpair.2

/-- Correctness about well-foundedness of every relation in the domain. -/
def Correct (A : Domain) := ∀ r, A (relation r) →
  (∀ Y, A Y → (∀ a, (∀ b, r b a → Y b) → Y a) → ∀ a, Y a) → WellFounded r

/-- All models in the family can read the relation and the parameter.
Each also contains codes for models at all lower indices. -/
structure Family (r : ℕ → ℕ → Prop) (X : ℕ → Prop) (u : ℕ → ℕ → ℕ → Prop) : Prop where
  models : ∀ a i, Comprehension (columns (u a i))
  correct : ∀ a i, Correct (columns (u a i))
  param : ∀ a i, columns (u a i) X
  knows : ∀ a i, columns (u a i) (relation r)
  smaller : ∀ a i b, r b a → columns (u a i) (u b i)
  strict : ∀ a i b, r b a → Set.ofPred (columns (u b i)) ⊂ Set.ofPred (columns (u a i))
  reflects : ∀ a i b, r b a → ∀ Y, columns (u a i) Y →
    ∃ j, columns (u a i) (u b j) ∧ columns (u b j) Y

def Reflection := ∀ r : ℕ → ℕ → Prop, WellFounded r → ∀ X, ∃ u, Family r X u

end Hstar.Power.Omega

noncomputable section
namespace Hstar.Observation.Completion.Reflection.Omega

open Shallow.Basis (concrete hd_pair tl_pair)
open PartrecCompiler (leftC rightC left_num right_num pairC pair_num)
open Power.Omega (columns relation)
local notation "Z" => embed (Algebra.denote Term.k)
local notation "N" => embed (Algebra.denote Term.inr)
local notation "B" => embed (Algebra.denote Term.b)

/-- Store all zero-sets of a model in one set of numbers. -/
def code (p : Completion) (n : ℕ) :=
  read Z N (entry p (digit n.unpair.1)) n.unpair.2

theorem columns_code (p : Completion) : columns (code p) = domain p := by
  funext X
  apply propext
  simp only [columns,code,Nat.unpair_pair]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,(inside_iff _ _).mpr ⟨i,rfl⟩,rfl⟩
  rintro ⟨x,mx,rfl⟩
  obtain ⟨i,rfl⟩ := (inside_iff _ _).mp mx
  exact ⟨i,rfl⟩

theorem Certificate.code_mem {p q : Completion} (h : Certificate q) (mp : inside q p) :
    domain q (code p) := by
  have m := h.1.terms
  let v := comp (app concrete.hd p) (embed leftC)
  have b : inside q v := m.compose (m.ap m.hd mp) (m.finite _)
  refine ⟨_,m.ap (m.ap (m.finite (Algebra.denote Term.s)) b) (m.finite rightC),?_⟩
  funext n
  simp only [code,read,entry,subs_apply,v,comp_apply]
  simp only [← show digit = Generation.run Z N from rfl,digit_eq,app_embed,left_num,right_num]

theorem Correct.arithmetic {p : Completion} (a : Certificate p) (h : Correct p) :
    Power.Omega.Correct (domain p) := by
  rintro r ⟨f,mf,eq⟩ ind
  have m := a.1.terms
  let u := comp (app B f) (embed pairC)
  have mu : inside p u := m.compose (m.ap (m.finite _) mf) (m.finite _)
  have graph : Iteration.graph u = r := by
    funext b c
    apply propext
    rw [Iteration.graph,comp_apply]
    change app (comp f (app (embed pairC) (digit b))) (digit c) = _ ↔ _
    rw [comp_apply,digit_eq,digit_eq,app_embed,app_embed,pair_num,← digit_eq]
    change read Z N f (Nat.pair b c) ↔ _
    rw [eq,relation,Nat.unpair_pair]
  rw [← graph,← Iteration.inductive_iff]
  simp only [Iteration.inductiveOn,Iteration.inductionTest,Check.over_iff]
  apply h _ mu
  intro g mg
  have hg := ind _ ⟨g,mg,rfl⟩
  rw [← graph] at hg
  exact hg

theorem name (X : ℕ → Prop) : read Z N (Kernel.reprSet (Set.ofPred X)) = X := by
  funext n
  apply propext
  unfold read
  rw [show Generation.run Z N n = _ from digit_eq n]
  change n ∈ Kernel.extent (Kernel.reprSet (Set.ofPred X)) ↔ _
  rw [Kernel.extent_repr]
  rfl

theorem Iteration.Reflects.arithmetic (v : Iteration.Reflects) : Power.Omega.Reflection := by
  intro r hr X
  let x := Kernel.reprSet (Set.ofPred X)
  let u := Kernel.reprSet (Set.ofPred (relation r))
  obtain ⟨t,h⟩ := v _ hr (pair x u)
  refine ⟨fun a i => code (index t a i),?_⟩
  constructor <;> simp only [columns_code]
  · exact fun a i => (h.model a i).comprehension
  · exact fun a i => (h.correct a i).arithmetic (h.model a i)
  · intro a i
    have m := (h.model a i).1.terms
    have b := m.ap m.hd (h.contains a i)
    rw [hd_pair] at b
    exact ⟨_,b,name X⟩
  · intro a i
    have m := (h.model a i).1.terms
    have b := m.ap m.tl (h.contains a i)
    rw [tl_pair] at b
    exact ⟨_,b,name _⟩
  · exact fun a i b e => (h.model a i).code_mem (h.below a i b e)
  · exact fun _ i _ e => h.strict e i
  rintro a i b e _ ⟨y,my,rfl⟩
  obtain ⟨j,mj,m⟩ := h.reflect a i b e y my
  exact ⟨j,(h.model a i).code_mem mj,y,m,rfl⟩

theorem Iteration.consequence (v : Iteration.claim.True) : Power.Omega.Reflection :=
  (Iteration.claim_iff.mp v).arithmetic

end Hstar.Observation.Completion.Reflection.Omega
end
