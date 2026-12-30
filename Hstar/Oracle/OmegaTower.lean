module

public import Hstar.Oracle.OmegaCertificate
import Hstar.Oracle.CompletedOrder

/-! # A reflection principle giving strictly larger arithmetic models

Containing one completed witness entails seeing every set of the model
it codes, together with a diagonal set the model omits. A single parameter
can carry a whole countable family of such witnesses.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Omega
open Shallow.Basis (concrete hd_pair)
open Generation (run run_mem)
local notation "Z" => embed (Algebra.denote Term.k)
local notation "N" => embed (Algebra.denote Term.inr)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "S" => embed (Algebra.denote Term.s)

/-- Each parameter lies in some countable subalgebra certified by truth rows. -/
def Reflects := ∀ x, ∃ p, Certificate p ∧ inside p x

theorem reflects : Reflects := by
  intro x
  obtain ⟨p,hp,hx,_⟩ := exists_elementary x
  exact ⟨p,hp,hx⟩

variable {p q x : Completion}

theorem Certificate.digit_mem (h : Certificate q) (n : ℕ) : inside q (digit n) :=
  let m := h.1.terms
  run_mem (m.finite _) (fun _ => m.ap (m.finite _)) n

theorem Certificate.inclusion (h : Certificate q) (u : inside q p) (v : inside p x) : inside q x := by
  obtain ⟨n,rfl⟩ := (inside_iff p x).mp v
  have m := h.1.terms
  exact m.ap (m.ap m.hd u) (h.digit_mem n)

def diagonal (p : Completion) (n : ℕ) := ¬ read Z N (entry p (digit n)) n

theorem omitted (p : Completion) : ¬ domain p (diagonal p) := by
  rintro ⟨x,hx,eq⟩
  obtain ⟨n,rfl⟩ := (inside_iff p x).mp hx
  exact iff_not_self (Iff.of_eq (congrFun eq n))

theorem Certificate.diagonal_mem (h : Certificate q) (u : inside q p) : domain q (diagonal p) := by
  have m := h.1.terms
  let v := comp (app concrete.hd p) concrete.hd
  have mv : inside q v := m.compose (m.ap m.hd u) m.hd
  obtain ⟨i,hi⟩ := h.2.atom _ BOT (m.ap (m.ap (m.finite (Algebra.denote Term.s)) mv) m.hd)
    (m.finite _)
  obtain ⟨j,hj⟩ := h.2.atom BOT TOP (m.finite _) (m.finite _)
  obtain ⟨k,hk⟩ := h.2.imply i j
  obtain ⟨x,mx,hx⟩ := h.2.collect k BOT (m.finite _)
  refine ⟨x,mx,funext fun n => propext ((hx n).trans ?_)⟩
  have me := m.pairing (h.digit_mem n) (m.finite ⊥)
  refine (hk _ me).trans (imp_congr ((hi _ me).trans ?_) ((hj _ me).trans ?_))
  · simp only [v,subs_apply,comp_apply,hd_pair,bot_apply,entry,read,digit]
  simp only [bot_apply,top_apply]
  exact iff_of_false (fun eq => Behavior.bot_ne_top (embedding.injective eq)) id

theorem Certificate.strict (h : Certificate q) (u : inside q p) :
    Set.ofPred (domain p) ⊂ Set.ofPred (domain q) := by
  refine ⟨?_,fun a => omitted p (a (h.diagonal_mem u))⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,h.inclusion u hx,rfl⟩

theorem Certificate.outside (h : Certificate p) : ¬ inside p p :=
  fun u => omitted p (h.diagonal_mem u)

theorem Reflects.cover (r : Reflects) (b : ℕ → Completion) :
    ∃ q, Certificate q ∧ ∀ i, inside q (b i) := by
  obtain ⟨t,ht⟩ := tabulate b
  obtain ⟨q,h,htq⟩ := r t
  exact ⟨q,h,fun i => (ht i) ▸ h.1.terms.ap htq (h.digit_mem i)⟩

theorem Reflects.above (r : Reflects) (b : ℕ → Completion) :
    ∃ q, Certificate q ∧ ∀ i, Set.ofPred (domain (b i)) ⊂ Set.ofPred (domain q) := by
  obtain ⟨q,h,u⟩ := r.cover b
  exact ⟨q,h,fun i => h.strict (u i)⟩

end Hstar.Observation.Completion.Reflection.Omega
