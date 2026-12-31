module

public import Hstar.Oracle.FamilyProof

/-! # Family formation is itself a finite proof obligation

Context and fiber symmetry, transitivity and transport compile to five
closed formulas. Thus the side condition on the derived typing rules
requires no semantic oracle.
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
namespace Formation

def pairE (x y : Exp n) := Exp.ap (.post .pair x) y
def r (g : Ty) (i j : Fin n) := g.check (pairE (.var i) (.var j))
def t (a : Ty) (e i j : Fin n) := a.check (pairE (pairE (.var i) (.var j)) (.var e))

def ctx (g : Ty) : Form 0 :=
  .meet (.all (.all ((r g 0 1).imp (r g 1 0))))
    (.all (.all (.all ((r g 0 1).imp ((r g 1 2).imp (r g 0 2))))))

def fibers (g a : Ty) : Form 0 := .meet
  (.all (.all (.all ((r g 0 0).imp ((t a 0 1 2).imp (t a 0 2 1))))))
  (.all (.all (.all (.all ((r g 0 0).imp
    ((t a 0 1 2).imp ((t a 0 2 3).imp (t a 0 1 3))))))))

def moves (g a : Ty) : Form 0 :=
  .all (.all (.all (.all ((r g 0 1).imp ((t a 0 2 3).imp (t a 1 2 3))))))

def invariant (g p : Ty) : Form 0 :=
  .all (.all ((r g 0 1).imp ((p.check (.var 0)).imp (p.check (.var 1)))))

theorem invariant_iff (g p : Ty) : (invariant g p).true o ↔
    ∀ e f, Rel o g e f → Ty.Has o p e → Ty.Has o p f := by
  simp only [invariant,Form.true,Form.holds,Form.holds_imp,r,Ty.check_at,pairE,Exp.run]
  exact ⟨fun h e f => h f e,fun h f e => h e f⟩

def check (g a : Ty) := (ctx g).meet ((fibers g a).meet (moves g a))

theorem ctx_iff (g : Ty) : (ctx g).true o ↔ Partial (Rel o g) := by
  simp only [ctx,Form.true,Form.holds,Form.holds_imp,r,Ty.check_at,pairE,Exp.run]
  constructor
  · rintro ⟨i,j⟩
    exact ⟨fun {x y} => i y x,fun {x y z} => j z y x⟩
  exact fun h => ⟨fun _ _ => h.symm,fun _ _ _ => h.trans⟩

theorem fibers_iff (g a : Ty) : (fibers g a).true o ↔
    ∀ e, Rel o g e e → Partial (At o a e) := by
  simp only [fibers,Form.true,Form.holds,Form.holds_imp,r,t,Ty.check_at,pairE,Exp.run]
  constructor
  · rintro ⟨i,j⟩ e h
    exact ⟨fun {x y} => i y x e h,fun {x y z} => j z y x e h⟩
  exact fun h => ⟨fun _ _ e k => (h e k).symm,fun _ _ _ e k => (h e k).trans⟩

theorem moves_iff (g a : Ty) : (moves g a).true o ↔
    ∀ e f x y, Rel o g e f → At o a e x y → At o a f x y := by
  simp only [moves,Form.true,Form.holds,Form.holds_imp,r,t,Ty.check_at,pairE,Exp.run]
  exact ⟨fun h e f x y => h y x f e,fun h y x f e => h e f x y⟩

theorem check_iff (g a : Ty) : (check g a).true o ↔ Good o g a := by
  change ((ctx g).true o ∧ (fibers g a).true o ∧ (moves g a).true o) ↔ _
  rw [ctx_iff,fibers_iff,moves_iff]
  exact ⟨fun h => ⟨h.1,h.2.1 _,h.2.2 _ _ _ _⟩,
    fun h => ⟨h.ctx,fun _ => h.fiber,fun _ _ _ _ => h.move⟩⟩

end Formation

variable (d : core b ⊆ s) (j : wiring ⊆ s)
include d j

theorem context_iff (g : Ty) : Context s g ↔ Proves s (claim (Formation.ctx g)) :=
  ⟨fun p => by_models d j fun m => (Formation.ctx_iff g).mpr (p m),
    fun p _ _ _ m => (Formation.ctx_iff g).mp (m.proof p)⟩

theorem stable_iff (g p : Ty) : Stable s g p ↔ Proves s (claim (Formation.invariant g p)) :=
  ⟨fun h => by_models d j fun m => (Formation.invariant_iff g p).mpr fun _ _ => h m,
    fun h _ _ _ m => (Formation.invariant_iff g p).mp (m.proof h) _ _⟩

theorem well_iff (g a : Ty) : Well s g a ↔ Proves s (claim (Formation.check g a)) :=
  ⟨fun p => by_models d j fun m => (Formation.check_iff g a).mpr (p m),
    fun p _ _ _ m => (Formation.check_iff g a).mp (m.proof p)⟩

end Family
end Hstar.Observation.Completion.Reflection.FirstOrder
