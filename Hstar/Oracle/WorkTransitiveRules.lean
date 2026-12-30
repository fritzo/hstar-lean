module

public import Hstar.Oracle.WorkZero
import Hstar.Oracle.CompletedLimits
import Hstar.Oracle.CompletedOrder
public import Hstar.Oracle.WorkTransitiveTerms
import Hstar.Oracle.CompletedClosure
import Hstar.Oracle.WorkTransitiveLaws

/-! # Native equations and two-variable rules for both closures
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection.Work
open Flat
open Flat.Exchange (meaning)
open DataTerms (value value_app value_comp)
open Shallow.Basis (concrete)
open Formal (push first second)
open Flat.Spell (atom deny neg)
local infixl:70 " ▹ " => Term.app
local infixr:60 " ◆ " => Term.comp
local notation "BOT" => Term.bottom
local notation "TOP" => Term.top
local notation "I" => Term.identity
local notation "K" => Term.k
local notation "Y" => Term.leastFixedPoint
local notation "T" => Spell.top
local notation "v(" x ")" => value x
local notation "V" => Term.closure
local notation "D" => Term.div
namespace Saturate
local notation "L" => Saturate.l
local notation "R" => Saturate.r
local notation "vc" => Completion.embed (Algebra.denote Term.closure)
local notation "yc" => Completion.embed (Algebra.denote Term.leastFixedPoint)
local notation "ic" => Completion.embed (Algebra.denote Term.identity)

def constants : Bundle :=
  [ground ⟨[],closed L⟩,ground ⟨[],closed R⟩,ground ⟨[],.le L R⟩,ground ⟨[],.le R V⟩,
   ground ⟨[],.eq (Y ◆ L) Y⟩,ground ⟨[],.eq (Y ◆ R) Y⟩,
   ground ⟨[],.eq (R ◆ L) R⟩,ground ⟨[],.eq (L ◆ R) R⟩,
   ground ⟨[],.eq (V ◆ R) V⟩,ground ⟨[],.eq (R ◆ V) V⟩,
   ground ⟨[],.eq (V ◆ L) V⟩,ground ⟨[],.eq (L ◆ V) V⟩]

theorem constants_ok : Certified constants := by
  obtain ⟨a,b,c,d⟩ := operators
  obtain ⟨e,f⟩ := least
  obtain ⟨g,h,i,j,k,m⟩ := absorb
  unfold constants
  iterate 12 (refine certified_cons ?_ ?_; rotate_left)
  all_goals first | exact nil | intro σ _; simp only [ground,closed,Claim.True,Tag.read,
    value_comp,show v(V) = vc from rfl,show v(Y) = yc from rfl]; assumption

def localLaws : Bundle :=
  [one fun f => ⟨[],.eq (L ▹ f) ((V ▹ f) ◆ f)⟩,
   one fun f => ⟨[],.eq (R ▹ f) (f ◆ (V ▹ f))⟩,
   one fun f => ⟨[],.eq (V ▹ f) (Term.identity.join (R ▹ f))⟩,
   two fun f g => ⟨[],.le ((L ▹ (f ◆ g)) ◆ f) (f ◆ (L ▹ (g ◆ f)))⟩,
   two fun f g => ⟨[],.le ((R ▹ (f ◆ g)) ◆ f) (f ◆ (R ▹ (g ◆ f)))⟩]

theorem local_ok : Certified localLaws := by
  unfold localLaws
  iterate 5 (refine certified_cons ?_ ?_; rotate_left)
  all_goals first | exact nil | intro σ _; simp only [one,two,Claim.True,value_app,
    value_comp,l_apply,r_apply,join_value,show v(V) = vc from rfl,show v(I) = ic from rfl]
  · rfl
  · rfl
  · exact unfold _
  · exact (rotate ..).1
  exact (rotate ..).2

def tests : Bundle :=
  unary (fun f => .eq (L ▹ f) f) (fun f => .le (f ◆ f) f) ++
  unary (fun f => .eq (R ▹ f) f) (fun f => .le (f ◆ (Term.identity.join f)) f)

theorem tests_ok : Certified tests := by
  apply Certified.append <;> apply certify_unary <;> intro f
  · rw [Claim.True,Claim.True,value_app,l_apply,value_comp,left_iff]
  rw [Claim.True,Claim.True,value_app,r_apply,value_comp,join_value,right_iff]
  rfl

def sandwich : Bundle :=
  [two fun f g => ⟨[.le f g,.le g (R ▹ f)],.eq (Y ▹ g) (Y ▹ f)⟩,
   two fun f g => ⟨[.le f g,.le g (R ▹ f)],.eq (g ◆ (V ▹ f)) (R ▹ f)⟩,
   two fun f g => ⟨[.le f g,.le g (R ▹ f)],.eq (V ▹ g) (V ▹ f)⟩]

theorem sandwich_ok : Certified sandwich := by
  unfold sandwich
  iterate 3 (refine certified_cons ?_ ?_; rotate_left)
  all_goals first | exact nil | intro σ h; change v(σ 0) ≤ v(σ 1) ∧ v(σ 1) ≤ v(R ▹ σ 0) at h
  all_goals rw [value_app,r_apply] at h
  all_goals simp only [two]
  · rw [Claim.True,value_app,value_app]
    exact (same h.1 h.2).2.1
  · rw [Claim.True,value_comp,value_app,value_app,r_apply]
    apply ext_app
    intro x
    rw [right,comp_apply,comp_apply]
    exact (interval h.1).mp h.2 _ (map_closure_le _ _)
  rw [Claim.True,value_app,value_app]
  exact (same h.1 h.2).1

end Saturate

end Hstar.Observation.Completion.Reflection.Work
