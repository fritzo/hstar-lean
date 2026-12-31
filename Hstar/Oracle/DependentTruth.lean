module

public import Hstar.Oracle.DependentBinding

/-! # Propositions with one canonical proof and equality transport

A proposition in context is a refinement on the environment. Its type of
proofs admits only the identity program. Quantification over any previously
formed family still has this property. Equality here compares raw outputs.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Ty
local notation "I" => Term.identity
local notation "U" => Finite.unc
local infixr:50 " ⇛ " => Ty.arr
local notation "W" => Term.k ▹ I

def proof (p : Ty) := (equal first W).both (p.pull second)
def allIn (a p : Ty) := any.every (a.implies p)
def EqIn (s : Bundle) (g : Ty) (t u : Term) := Proves s (g.sub (equal t u))

variable {g a c p : Ty} {t u v : Term}
section
variable (m : Interprets o s) (d : core b ⊆ s)
include m d

theorem proof_at (a : Ty) (e x : A) :
    a.proof.Fiber o e x ↔ x = o.const I ∧ Has o a e := by
  rw [proof,Fiber,both_iff m d,equal_iff m d,Has,m.couple_first d,m.couple_second d,m.const]

theorem allIn_at (a p : Ty) (e : A) :
    Has o (a.allIn p) e ↔ ∀ x, a.Fiber o e x → Has o p (couple o x e) := by
  simp only [allIn,all_iff m d,implies_iff m d,Fiber]

end

variable (d : core b ⊆ s) (j : wiring ⊆ s)
include d j

theorem eqIn_iff : EqIn s g t u ↔ ∀ {A : Type} [Nonempty A] {o : Ops A},
    Interprets o s → ∀ e, Has o g e → o.post t e = o.post u e := by
  rw [EqIn,sub_iff d j]
  exact ⟨fun h _ _ _ m e i => (equal_iff m d ..).mp (h m e i),
    fun h _ _ _ m e i => (equal_iff m d ..).mpr (h m e i)⟩

theorem proof_iff : Section s g p.proof W ↔ Proves s (g.sub p) := by
  rw [section_iff d j,sub_iff d j]
  constructor
  · exact fun h _ _ _ m e i => ((proof_at m d ..).mp (h m e i)).2
  exact fun h _ _ _ m e i => (proof_at m d ..).mpr ⟨m.const _ _,h m e i⟩

theorem allIn_iff : Proves s (g.sub (a.allIn p)) ↔ Proves s ((g.extend a).sub p) := by
  rw [sub_iff d j,sub_iff d j]
  constructor
  · intro h A _ o m w r
    obtain ⟨e,x,i,k,rfl⟩ := (extend_iff m d ..).mp r
    exact (allIn_at m d ..).mp (h m _ i) _ k
  intro h A _ o m e i
  exact (allIn_at m d ..).mpr fun _ k => h m _ ((extend_at m d ..).mpr ⟨i,k⟩)

theorem proof_forall :
    Section s g (a.allIn p).proof W ↔ Section s (g.extend a) p.proof W := by
  rw [proof_iff d j,proof_iff d j,allIn_iff d j]

theorem Section.irrelevant (h : Section s g p.proof t) (k : Section s g p.proof u) :
    EqIn s g t u := by
  apply (eqIn_iff d j).mpr
  intro A _ o m e i
  exact ((proof_at m d ..).mp ((section_iff d j).mp h m e i)).1.trans
    ((proof_at m d ..).mp ((section_iff d j).mp k m e i)).1.symm

theorem EqIn.subst (h : EqIn s g t u) (k : Section s g (a.inst t) v) :
    Section s g (a.inst u) v := by
  apply (section_iff d j).mpr
  intro A _ o m e i
  rw [inst_at m d,← (eqIn_iff d j).mp h m e i]
  exact (inst_at m d ..).mp ((section_iff d j).mp k m e i)

theorem EqIn.convert (h : EqIn s g t u) (k : Section s g a t) : Section s g a u := by
  apply (section_iff d j).mpr
  intro A _ o m e i
  rw [← (eqIn_iff d j).mp h m e i]
  exact (section_iff d j).mp k m e i

theorem EqIn.congr (h : EqIn s g t u) (f : Term) : EqIn s g (f ◆ t) (f ◆ u) := by
  apply (eqIn_iff d j).mpr
  intro A _ o m e i
  rw [m.dot,m.dot,(eqIn_iff d j).mp h m e i]

theorem EqIn.beta (g : Ty) (f x : Term) :
    EqIn s g (pointwise (U ▹ f) x) (f ◆ graph x) := by
  apply (eqIn_iff d j).mpr
  intro A _ o m e _
  rw [m.sub,m.beta d,m.dot,graph,m.push_at,m.identity]

theorem EqIn.eta_pair (h : Section s g (a.sigma c) t) :
    EqIn s g (push (first ◆ t) (second ◆ t)) t := by
  apply (eqIn_iff d j).mpr
  intro A _ o m e i
  obtain ⟨x,y,_,_,k⟩ := (sigma_iff m d ..).mp ((section_iff d j).mp h m e i)
  rw [m.push_at,m.dot,m.dot,← k,m.couple_first d,m.couple_second d]

end Ty
end Hstar.Observation.Completion.Reflection.FirstOrder
