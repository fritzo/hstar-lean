module

public import Hstar.Oracle.WorkProductUnique
public import Hstar.Oracle.WorkFixedNative
import Hstar.Oracle.LoopDomain
public import Hstar.Oracle.WorkFusionKeys
import Hstar.Oracle.WorkMaskRules
import Hstar.Oracle.WorkRestrictedUnique

/-! # Signed Horn steps from product recursion and a guarded implication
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
namespace Fusion
local notation "U" => Fixed.native.test
local notation "N" => Fixed.native.reject
local notation "M" => mask
local notation "B" => Term.b
local notation "R" => callback
local notation "yc" => Completion.embed (Algebra.denote Term.leastFixedPoint)

theorem callback_live : ¬ UniqueFix v(callback) := by
  intro u
  have h := (empty byCallback).mp u
  apply h v(Delta.alphabet.z)
  exact (Loop.recognizes Exchange.validOrbit _).mpr ⟨0,rfl⟩

def whenStrict (p f : Term) := M p ◆ (B ▹ f)

theorem when_iff (p f : Term) :
    UniqueFix v(whenStrict p f) ↔ ((strict p).True → UniqueFix v(f)) := by
  rw [whenStrict,value_comp,value_app]
  change UniqueFix (comp v(M p) (app (Completion.embed (Algebra.denote B)) v(f))) ↔ _
  rw [disjunction (byMask p),mask_unique]
  exact or_iff_not_imp_left.trans (by rw [not_not])

theorem callback_iff (f : Term) : UniqueFix v(callback ◆ (B ▹ f)) ↔ UniqueFix v(f) := by
  rw [value_comp,value_app]
  change UniqueFix (comp v(callback) (app (Completion.embed (Algebra.denote B)) v(f))) ↔ _
  rw [disjunction byCallback,or_iff_right callback_live]

def guarded : Bundle :=
  [two fun p f => ⟨[strict p,U (whenStrict p f)],U f⟩,
   two fun p f => ⟨[N f,U (whenStrict p f)],.no .strict p⟩,
   two fun p f => ⟨[strict p,N f],N (whenStrict p f)⟩,
   two fun p f => ⟨[N (whenStrict p f)],strict p⟩,
   two fun p f => ⟨[N (whenStrict p f)],N f⟩,
   two fun p f => ⟨[U f],U (whenStrict p f)⟩,
   two fun p f => ⟨[.no .strict p],U (whenStrict p f)⟩]

theorem guarded_ok : Certified guarded := by
  unfold guarded
  iterate 7 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  all_goals intro σ h; simp only [two,List.Forall,Fixed.native.pos,Fixed.native.neg,
    when_iff] at h ⊢
  · exact h.2 h.1
  · exact fun t => h.1 (h.2 t)
  · exact fun i => h.2 (i h.1)
  · exact Classical.byContradiction fun i => h fun t => (i t).elim
  · exact fun t => h fun _ => t
  · exact fun _ => h
  exact fun t => (h t).elim

def products : Bundle :=
  [two fun f g => ⟨[U f,U g],U (parallel f g)⟩,
   two fun f g => ⟨[U (parallel f g)],U f⟩,two fun f g => ⟨[U (parallel f g)],U g⟩,
   two fun f g => ⟨[],.eq (Y ▹ parallel f g) (.pair ▹ (Y ▹ f) ▹ (Y ▹ g))⟩]

theorem products_ok : Certified products := by
  unfold products
  iterate 4 (refine certified_cons ?_ ?_; rotate_left)
  · exact nil
  · exact fun σ h => (conjunction ..).mpr h
  · exact fun σ h => ((conjunction ..).mp h).1
  · exact fun σ h => ((conjunction ..).mp h).2
  intro σ _
  simp only [two,Claim.True,value_app]
  exact pair_least _ _

def live : Bundle := ground ⟨[],N R⟩ ::
  (unary (fun f => U (R ◆ (B ▹ f))) U ++ unary (fun f => N (R ◆ (B ▹ f))) N)

theorem live_ok : Certified live := by
  refine certified_cons (fun _ _ => callback_live) ?_
  apply Certified.append <;> apply certify_unary
  · exact callback_iff
  exact fun f => not_congr (callback_iff f)

end Fusion

end Hstar.Observation.Completion.Reflection.Work
