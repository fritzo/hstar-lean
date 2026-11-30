module

public import Hstar.FinitePayloadCost
public import Hstar.Clocked.SectionJoin
import Hstar.GenericABind.HeadLaws
public import Hstar.A.Definable
public import Hstar.GenericABind.DynamicHead
import Hstar.GenericABind.ConcreteAdequacy

/-! Dynamic payload coverage has a common input cover. Each payload
may extend the live world according to the binders opened on its path. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation
open Observation.Behavior

structure DynamicPayloadCover (ps : List PairChoice) (world : PairCodes)
    (a fuel next : Nat) (x : Expr 0) (c : Code) where
  count : Nat
  template : HeadExpr (Fin count)
  payloads : Fin count → Code
  bound : ∀ env : Fin count → Behavior, template.eval env ≤ app (ofCode (world a).2) (payloadJoin env)
  retains : CostDemand (fuel - 1) c (template.instantiate payloads)
  exposes : ∀ i, ∃ (mid : Nat) (z : List Nat) (payload : Expr 0) (fields : List (Expr 0))
    (world' : PairCodes),
    Exposes next x [] mid ⟨z, some (.sec a), payload :: fields⟩ ∧ fields.length = z.length ∧
      world'.Admissible ∧ (∀ b < next, world' b = world b) ∧
        ChoiceCode ps world' (payload.round z) (payloads i)

def DynamicPayloadCoverage : Prop :=
  ∀ ps fuel, (∀ k, k < fuel → ChoiceLiftAt ps k) →
    ∀ (world : PairCodes), world.Admissible →
    ∀ (next a : Nat) (x : Expr 0) (c : Code) (xs : List (Expr 0)) (cs : List Code) (pad : Nat),
      a < next → LiveAt next x → LiveStack next xs →
      ChoiceCode ps world x c → List.Forall₂ (ChoiceCode ps world) xs cs →
      (∀ y : Expr 0, x ≠ .app (.atom (.sec a)) y) → BalancedInputAt a next x →
      Within fuel (world a).1 (c :: (cs ++ List.replicate pad .top)) →
        Nonempty (DynamicPayloadCover ps world a fuel next x c)

theorem dynamic_retraction_of_payload_coverage (cover : DynamicPayloadCoverage) :
    DynamicBalancedRetractionStep := by
  intro ps fuel ih world hadm next a x c xs cs pad ha hx hxs hcode hcodes hlit hbal hw
  obtain ⟨w⟩ := cover ps fuel ih world hadm next a x c xs cs pad ha hx hxs hcode hcodes hlit hbal hw
  obtain ⟨cost, hcost, hr⟩ := (CostDemand.refl fuel (world a).1).observe
    (.cons w.retains (CostDemand.list_refl _ _)) hw
  obtain ⟨i, subcost, hsubcost, hrun⟩ :=
    admissible_payload_cover_cost _ _ (hadm a) w.template w.bound w.payloads hr
  obtain ⟨mid, z, payload, fields, world', he, hlen, hadm', hagree, hcode'⟩ := w.exposes i
  have hscope := he.live hx (.nil _)
  obtain ⟨last, head, he'⟩ := ih subcost (Nat.lt_of_lt_of_le hsubcost hcost) world' hadm'
    mid (payload.round z) (w.payloads i) xs cs pad (hscope.args.head.round _) (hxs.weaken hscope.advance)
    hcode' (ChoiceCode.change_world_stack hcodes hxs hagree) hrun
  exact ⟨last, head, .payload he hlen he'⟩

theorem closed_adequacy_of_dynamic_payload_coverage (cover : DynamicPayloadCoverage) (m : SKJA) :
    Observes (m.insert genericA) ↔ Observation.Converges (m.compile (.ofTerm .aConstructor)) :=
  closed_adequacy_of_dynamic_retraction (dynamic_retraction_of_payload_coverage cover) m

namespace DynamicPayloadCover

def literal_section {ps : List PairChoice} {world : PairCodes} {a fuel next : Nat}
    {payload : Expr 0} {c : Code} (hadm : world.Admissible) (h : ChoiceCode ps world payload c) :
    DynamicPayloadCover ps world a fuel next (.app (.atom (.sec a)) payload) (.app (world a).2 c) where
  count := 1
  template := .app (.const (world a).2) (.var 0)
  payloads := fun _ => c
  bound env := app_mono le_rfl (le_payloadJoin env 0)
  retains := CostDemand.refl _ _
  exposes _ := ⟨next, [], payload, [], world,
    .app (.atom (by intro i he; cases he)), rfl, hadm, fun _ _ => rfl,
      by simpa only [Expr.round_nil] using h⟩

def empty {ps : List PairChoice} {world : PairCodes} {a fuel next : Nat} {x : Expr 0} {c : Code}
    (h : CostDemand (fuel - 1) c .bot) : DynamicPayloadCover ps world a fuel next x c where
  count := 0
  template := .const .bot
  payloads := Fin.elim0
  bound _ := _root_.bot_le
  retains := h
  exposes i := Fin.elim0 i

theorem empty_of_no_head {ps : List PairChoice} {world : PairCodes} {a fuel next : Nat}
    {x : Expr 0} {c : Code} (ih : ∀ k < fuel, ChoiceLiftAt ps k)
    (hadm : world.Admissible) (hlive : LiveAt next x) (hcode : ChoiceCode ps world x c)
    (hno : ¬ Converges next x) : Nonempty (DynamicPayloadCover ps world a fuel next x c) := by
  apply Nonempty.intro
  apply empty
  apply CostDemand.of_observe
  intro m hm args _ _ hw
  obtain ⟨k, hk, hr⟩ := (CostDemand.refl m c).observe (CostDemand.list_top (m - 1) args) hw
  have hlt : k < fuel := by have hpos := hw.cost_pos; omega
  exact (hno (ih k hlt world hadm next x c [] [] args.length hlive (.nil _) hcode .nil hr)).elim

def transport {ps : List PairChoice} {world : PairCodes} {a fuel next : Nat}
    {x y : Expr 0} {c d : Code} (w : DynamicPayloadCover ps world a fuel next y d)
    (hcost : CostDemand (fuel - 1) c d)
    (hexp : ∀ mid h, Exposes next y [] mid h → Exposes next x [] mid h) :
    DynamicPayloadCover ps world a fuel next x c where
  count := w.count
  template := w.template
  payloads := w.payloads
  bound := w.bound
  retains := hcost.trans w.retains
  exposes i := by
    obtain ⟨mid, z, payload, fields, world', he, hlen, hadm, hagree, hcode⟩ := w.exposes i
    exact ⟨mid, z, payload, fields, world', hexp _ _ he, hlen, hadm, hagree, hcode⟩

def join {ps : List PairChoice} {world : PairCodes} {a fuel next : Nat}
    {x y : Expr 0} {c d : Code} (u : DynamicPayloadCover ps world a fuel next x c)
    (v : DynamicPayloadCover ps world a fuel next y d) :
    DynamicPayloadCover ps world a fuel next (.app (.app (.code .j) x) y) (Code.join c d) := by
  let values : Fin (u.count + v.count) → Code := Fin.addCases u.payloads v.payloads
  let left := u.template.rename (Fin.castAdd v.count)
  let right := v.template.rename (Fin.natAdd u.count)
  refine ⟨u.count + v.count, HeadExpr.join left right, values, ?_, ?_, ?_⟩
  · intro env
    rw [HeadExpr.eval_join, HeadExpr.eval_rename, HeadExpr.eval_rename]
    apply sup_le
    · exact (u.bound _).trans (app_mono le_rfl (payloadJoin_le (fun i => le_payloadJoin env _)))
    · exact (v.bound _).trans (app_mono le_rfl (payloadJoin_le (fun i => le_payloadJoin env _)))
  · rw [HeadExpr.instantiate_join, HeadExpr.instantiate_rename, HeadExpr.instantiate_rename]
    have hl : (fun i => values (Fin.castAdd v.count i)) = u.payloads := by
      funext i
      exact Fin.addCases_left i
    have hr : (fun i => values (Fin.natAdd u.count i)) = v.payloads := by
      funext i
      exact Fin.addCases_right i
    rw [hl, hr]
    exact ((CostDemand.refl _ .j).app u.retains).app v.retains
  · intro i
    refine Fin.addCases (motive := fun i => ∃ mid z payload fields world',
      Exposes next (.app (.app (.code .j) x) y) [] mid ⟨z, some (.sec a), payload :: fields⟩ ∧
      fields.length = z.length ∧ world'.Admissible ∧ (∀ b < next, world' b = world b) ∧
        ChoiceCode ps world' (payload.round z) (values i)) ?_ ?_ i
    · intro j
      obtain ⟨mid, z, payload, fields, world', he, hl, ha, hg, hc⟩ := u.exposes j
      exact ⟨mid, z, payload, fields, world', .app (.app (.jLeft he)), hl, ha, hg, by
        simpa only [values, Fin.addCases_left] using hc⟩
    · intro j
      obtain ⟨mid, z, payload, fields, world', he, hl, ha, hg, hc⟩ := v.exposes j
      exact ⟨mid, z, payload, fields, world', .app (.app (.jRight he)), hl, ha, hg, by
        simpa only [values, Fin.addCases_right] using hc⟩

end DynamicPayloadCover

end Hstar.GenericABind
