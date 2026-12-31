module

public import Hstar.Oracle.DependentTruth
public import Hstar.Oracle.FamilyContext

/-! # Propositions and identity over partial equivalences

A proposition is an invariant refinement of environments. Its proof relation
relates all program pairs at true indices and none at false indices. Equality
is such a proposition. Transport along equality reuses the identical program.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.FirstOrder
open Work
open Formal (pointwise first second push)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
variable {A : Type} {n : ℕ} {o : Ops A} {s : Bundle} {b : Bool}
namespace Family
local notation "I" => Term.identity
local notation "U" => Finite.unc

def Stable (s : Bundle) (g p : Ty) :=
  ∀ {A : Type} [Nonempty A] {o : Ops A}, Interprets o s →
    ∀ {e f}, Rel o g e f → Ty.Has o p e → Ty.Has o p f

def domain (a : Ty) := a.pull (push (push first first) second)
def prop (p : Ty) := p.pull second
def eq (a : Ty) (t u : Term) := a.pull (push (push t u) I)
def all (a p : Ty) := (domain a).allIn p
def diagonal (g : Ty) := g.pull (push I I)
def Valid (s : Bundle) (g p : Ty) := Proves s ((diagonal g).sub p)

variable {g a c p : Ty} {t u v w : Term}
section
variable (m : Interprets o s) (d : core b ⊆ s)
include m d

theorem dom_iff (a : Ty) (e x : A) : (domain a).Fiber o e x ↔ At o a e x x := by
  rw [domain,Ty.Fiber,Ty.Has,m.push_at,m.push_at,m.couple_first d,m.couple_second d]
  rfl

theorem prop_iff (p : Ty) (e x y : A) : At o (prop p) e x y ↔ Ty.Has o p e := by
  rw [At,Ty.Fiber,prop,Ty.Has,m.couple_second d]

omit d in
theorem eq_iff (a : Ty) (t u : Term) (e : A) :
    Ty.Has o (eq a t u) e ↔ At o a e (o.post t e) (o.post u e) := by
  rw [eq,Ty.Has,m.push_at,m.push_at,m.identity]
  rfl

theorem all_iff (a p : Ty) (e : A) : Ty.Has o (all a p) e ↔
    ∀ x, At o a e x x → Ty.Has o p (couple o x e) := by
  simp only [all,Ty.allIn_at m d,dom_iff m d]

omit d in
theorem diagonal_iff (g : Ty) (e : A) : Ty.Has o (diagonal g) e ↔ Rel o g e e := by
  rw [diagonal,Ty.Has,m.push_at,m.identity]
  rfl

end

variable (d : core b ⊆ s) (j : wiring ⊆ s)
include d

theorem Stable.prop (h : Stable s g p) (k : Context s g) : Well s g (Family.prop p) := by
  intro A _ o m
  refine ⟨k m,?_,?_⟩
  · intro e _
    constructor
    · exact fun i => (prop_iff m d ..).mpr ((prop_iff m d ..).mp i)
    exact fun i _ => (prop_iff m d ..).mpr ((prop_iff m d ..).mp i)
  intro e f x y r i
  exact (prop_iff m d ..).mpr (h m r ((prop_iff m d ..).mp i))

theorem Stable.all (h : Stable s (extend g a) p) (k : Well s g a) :
    Stable s g (Family.all a p) := by
  intro A _ o m e f r i
  apply (all_iff m d ..).mpr
  intro x l
  have z := (k m).move ((k m).ctx.symm r) l
  exact h m ((extended m d ..).mpr ⟨r,z⟩) ((all_iff m d ..).mp i x z)

include j

theorem valid_iff : Valid s g p ↔ ∀ {A : Type} [Nonempty A] {o : Ops A},
    Interprets o s → ∀ e, Rel o g e e → Ty.Has o p e := by
  rw [Valid,Ty.sub_iff d j]
  exact ⟨fun h _ _ _ m e r => h m e ((diagonal_iff m ..).mpr r),
    fun h _ _ _ m e r => h m e ((diagonal_iff m ..).mp r)⟩

theorem erased (k : Context s g) (t u : Term) :
    Related s g (prop p) t u ↔ Valid s g p := by
  rw [related_iff d j,valid_iff d j]
  exact ⟨fun h _ _ _ m e r => (prop_iff m d ..).mp (h m _ _ r),
    fun h _ _ _ m e _ r => (prop_iff m d ..).mpr (h m e ((k m).left r))⟩

theorem Typed.eq (k : Well s g a) (h : Typed s g a t) (l : Typed s g a u) :
    Stable s g (Family.eq a t u) := by
  intro A _ o m e f r i
  have p := k m
  have q := p.fiber (p.ctx.left r)
  apply (eq_iff m ..).mpr
  apply p.move r
  exact q.trans (q.symm ((related_iff d j).mp h m _ _ r))
    (q.trans ((eq_iff m ..).mp i) ((related_iff d j).mp l m _ _ r))

theorem identity_iff (k : Well s g a) (l : Typed s g a u) :
    Valid s g (eq a t u) ↔ Related s g a t u := by
  rw [valid_iff d j,pointwise_iff d j k l]
  exact ⟨fun h _ _ _ m e i => (eq_iff m ..).mp (h m e i),
    fun h _ _ _ m e i => (eq_iff m ..).mpr (h m e i)⟩

theorem Related.transport (k : Well s (extend g a) c)
    (h : Related s g a t u) (l : Related s g (inst c t) v w) :
    Related s g (inst c u) v w := by
  apply (related_iff d j).mpr
  intro A _ o m e f r
  have p := (k m).ctx.left ((extended m d ..).mpr ⟨r,(related_iff d j).mp h m _ _ r⟩)
  have i := ((extended m d ..).mp p).1
  apply (inst_at m d ..).mpr
  exact (k m).move ((extended m d ..).mpr ⟨i,(related_iff d j).mp h m _ _ i⟩)
    ((inst_at m d ..).mp ((related_iff d j).mp l m e f r))

theorem forall_iff (i : Stable s (extend g a) p) :
    Valid s g (all a p) ↔ Valid s (extend g a) p := by
  rw [valid_iff d j,valid_iff d j]
  constructor
  · intro h A _ o m z r
    obtain ⟨k,l⟩ := (extend_iff m d ..).mp r
    have q : Rel o (extend g a) (couple o (o.post first z) (o.post second z)) z := by
      rw [extend_iff m d,m.couple_first d,m.couple_second d]
      exact ⟨k,l⟩
    exact i m q ((all_iff m d ..).mp (h m _ k) _ l)
  intro h A _ o m e k
  exact (all_iff m d ..).mpr fun _ l => h m _ ((extended m d ..).mpr ⟨k,l⟩)

end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
