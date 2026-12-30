module

public import Hstar.Oracle.ChoicesTree
import Hstar.Oracle.EquationReflection
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.ChoicesCorners

/-! # Every passing tree isolates each point by the same finite expression
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion
namespace Choices.Tree
open Reflection
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local infixl:70 " ◁ " => app
variable {D : Completion → Prop} {m x y : Completion} {t : Tree}

theorem Law.hits (h : t.Law D m) (i : D x) (f : t.Fits) (p : t.Passes) :
    run m x x TOP BOT t = TOP := by
  have a := f.1.resolve_right p.1
  obtain ⟨b,z⟩ : m ◁ x ◁ x ◁ BOT ◁ BOT = BOT ∧ m ◁ x ◁ x ◁ TOP ◁ TOP = TOP := by
    have l := h.diag i BOT
    have u := h.diag i TOP
    cases t with
    | tip k =>
      change k = Leaf.first at a
      subst k
      exact (show Leaf.first ≠ Leaf.second from by decide) f.2 |>.elim
    | fork k j l' r' =>
      rw [run,arg_same,arg_same] at l u
      exact ⟨le_antisymm ((app_mono (app_mono le_rfl (embed_bot_le _)) (embed_bot_le _)).trans_eq l)
        (embed_bot_le _),le_antisymm (le_embed_top _)
        (u.ge.trans (app_mono (app_mono le_rfl (le_embed_top _)) (le_embed_top _)))⟩
  obtain ⟨r,l⟩ := corners b
  rcases l with l|l
  · rcases r with r|r
    · exact (extremes ((corner l r).symm.trans z)).elim
    have k := h.diag i BOT
    have j := h.diag i TOP
    rw [right_only l r (.inl rfl) (.inl rfl)] at k
    rw [right_only l r (.inr rfl) (.inr rfl)] at j
    rw [right_only l r (.inr rfl) (.inl rfl)]
    have n := p.2
    generalize t.right = z' at k j n ⊢
    cases z' with
    | first => rfl
    | second => exact (n rfl).elim
    | low => exact (extremes j).elim
    | high => rfl
  exact left_live l a

theorem Law.misses (h : t.Law D m) (i : D x) (j : D y) (u : ¬ x ≤ y) :
    run m x y TOP BOT t = BOT := by
  obtain ⟨z,a,b⟩ := (separated_iff ..).mpr u
  have k := h x y i j z
  rwa [a,b] at k

theorem Law.discrete (h : t.Law D m) (f : t.Fits) (p : t.Passes)
    (i : D x) (j : D y) (e : x ≤ y) : x = y := by
  by_contra n
  have d := h.misses j i (fun v => n (le_antisymm e v))
  exact extremes (le_antisymm (embed_bot_le _)
    ((h.hits i f p).ge.trans ((mono e le_rfl _).trans_eq d)))

theorem Law.exact (h : t.Law D m) (f : t.Fits) (p : t.Passes) (i : D x) (j : D y) :
    run m x y TOP BOT t = BOT ↔ x ≠ y := by
  constructor
  · rintro e rfl
    exact extremes (e.symm.trans (h.hits i f p))
  exact fun n => h.misses i j (fun v => n (h.discrete f p i j v))

end Choices.Tree

end Hstar.Observation.Completion
