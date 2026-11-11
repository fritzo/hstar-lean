module

public import Hstar.GenericABindDominance
public import Hstar.GenericABindScoped
import Hstar.ClockedProjection
import Hstar.ClockedStrictness
import Hstar.GenericABindHeadLaws
import Hstar.GenericABindSoundness
import Mathlib.Data.List.Forall2
public import Hstar.GenericABindFiniteChoice
import Hstar.GenericABindChoiceClock

/-! Bounded concrete states for SKJA with a finite choice list and a
shared code assignment at every live pair name. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation
open Observation.Behavior

abbrev PairCodes := Nat → Code × Code

def PairCodes.Admissible (world : PairCodes) : Prop :=
  ∀ a, Algebra.Admissible (ofCode (world a).1) (ofCode (world a).2)

def PairChoice.codes (p : PairChoice) : Code × Code :=
  (.ofTerm p.retractionTerm, .ofTerm p.sectionTerm)

theorem PairChoice.codes_admissible (p : PairChoice) :
    Algebra.Admissible (ofCode p.codes.1) (ofCode p.codes.2) := by
  simpa only [PairChoice.codes, ← Behavior.denote_eq] using p.admissible

def PairCodes.choose (world : PairCodes) (next : Nat) (p : PairChoice) : PairCodes :=
  fun a => if a = next then p.codes else world a

theorem PairCodes.choose_agree (world : PairCodes) {next a : Nat} (p : PairChoice) (ha : a < next) :
    world.choose next p a = world a := by
  simp [PairCodes.choose, Nat.ne_of_lt ha]

inductive ChoiceCode (ps : List PairChoice) (world : PairCodes) : Expr 0 → Code → Prop where
  | code (c : Code) : ChoiceCode ps world (.code c) c
  | rigid (a : Nat) : ChoiceCode ps world (.atom (.rigid a)) .top
  | retract (a : Nat) : ChoiceCode ps world (.atom (.retract a)) (world a).1
  | sectionCode (a : Nat) : ChoiceCode ps world (.atom (.sec a)) (world a).2
  | constructorCode : ChoiceCode ps world genericA (.ofTerm (PairChoice.joinTerm ps))
  | app {f x c d} : ChoiceCode ps world f c → ChoiceCode ps world x d →
      ChoiceCode ps world (.app f x) (.app c d)

theorem ChoiceCode.change_world {ps : List PairChoice} {world world' : PairCodes}
    {t : Expr 0} {c : Code} (h : ChoiceCode ps world t c) {next : Nat}
    (ht : LiveAt next t) (agree : ∀ a < next, world' a = world a) :
    ChoiceCode ps world' t c := by
  induction h with
  | code c => exact .code c
  | rigid a => exact .rigid a
  | retract a =>
    cases ht with
    | atom _ ha => rw [← agree a ha]; exact .retract a
  | sectionCode a =>
    cases ht with
    | atom _ ha => rw [← agree a ha]; exact .sectionCode a
  | constructorCode => exact .constructorCode
  | app _ _ hf hx =>
    cases ht with
    | app htf htx => exact .app (hf htf) (hx htx)

theorem ChoiceCode.change_world_stack {ps : List PairChoice} {world world' : PairCodes}
    {args : List (Expr 0)} {cs : List Code} (h : List.Forall₂ (ChoiceCode ps world) args cs) {next : Nat}
    (ht : LiveStack next args) (agree : ∀ a < next, world' a = world a) :
    List.Forall₂ (ChoiceCode ps world') args cs := by
  induction h with
  | nil => exact .nil
  | cons hx hs ih => exact .cons (hx.change_world ht.head agree) (ih ht.tail)

theorem genericA_apply_head {next last : Nat} {t : Expr 0} {args : List (Expr 0)} {h : Head}
    (run : Exposes (next + 1) t (.atom (.retract next) :: .atom (.sec next) :: args) last h) :
    Exposes next genericA (t :: args) last h := by
  have he : ((t.rename Fin.succ).rename Fin.succ).openPair next = t := by
    rw [Expr.openPair, Expr.subst_after_rename, Expr.subst_after_rename]
    calc
      _ = t.subst Expr.var := by
        congr 1
        funext i
        exact Fin.elim0 i
      _ = t := Expr.subst_identity t
  apply Exposes.beta
  apply Exposes.bind
  change Exposes (next + 1)
    (.app (.app (((t.rename Fin.succ).rename Fin.succ).openPair next) (.atom (.retract next)))
      (.atom (.sec next))) args last h
  rw [he]
  exact .app (.app run)

private theorem genericA_head (next : Nat) :
    Exposes next genericA [] (next + 2)
      (⟨[next], some (.rigid next), [.atom (.retract (next + 1)), .atom (.sec (next + 1))]⟩) := by
  unfold genericA
  refine Exposes.lambda
    (h := ⟨[], some (.rigid next), [.atom (.retract (next + 1)), .atom (.sec (next + 1))]⟩) ?_
  apply Exposes.bind
  change Exposes (next + 2)
    (.app (.app (.atom (.rigid next)) (.atom (.retract (next + 1)))) (.atom (.sec (next + 1))))
    [] (next + 2) _
  exact .app (.app (.atom (by intro i he; cases he)))

def ChoiceLiftAt (ps : List PairChoice) (fuel : Nat) : Prop :=
  ∀ (world : PairCodes), world.Admissible →
    ∀ (next : Nat) (t : Expr 0) (c : Code) (args : List (Expr 0)) (cs : List Code) (pad : Nat),
      LiveAt next t → LiveStack next args → ChoiceCode ps world t c →
      List.Forall₂ (ChoiceCode ps world) args cs →
      Within fuel c (cs ++ List.replicate pad .top) → ∃ last h, Exposes next t args last h

def DynamicBalancedRetractionStep : Prop :=
  ∀ ps fuel, (∀ k, k < fuel → ChoiceLiftAt ps k) →
    ∀ (world : PairCodes), world.Admissible →
    ∀ (next a : Nat) (x : Expr 0) (c : Code) (xs : List (Expr 0)) (cs : List Code) (pad : Nat),
      a < next → LiveAt next x → LiveStack next xs →
      ChoiceCode ps world x c → List.Forall₂ (ChoiceCode ps world) xs cs →
      (∀ y : Expr 0, x ≠ .app (.atom (.sec a)) y) → BalancedInputAt a next x →
      Within fuel (world a).1 (c :: (cs ++ List.replicate pad .top)) →
        ∃ last h, Exposes next (.atom (.retract a)) (x :: xs) last h

private theorem pad_choice_code {ps : List PairChoice} {world : PairCodes}
    (c : Code) (full : List Code) (hfull : arity c ≤ full.length)
    (saturated : ∀ next args cs pad, LiveStack next args → List.Forall₂ (ChoiceCode ps world) args cs →
      arity c ≤ args.length → full = cs ++ List.replicate pad .top →
      ∃ last h, Exposes next (.code c) args last h) (pad next : Nat)
    {args : List (Expr 0)} {cs : List Code} (ht : LiveStack next args)
    (hs : List.Forall₂ (ChoiceCode ps world) args cs)
    (he : full = cs ++ List.replicate pad .top) :
    ∃ last h, Exposes next (.code c) args last h := by
  induction pad generalizing next args cs with
  | zero =>
    apply saturated next args cs 0 ht hs ?_ he
    simpa only [he, List.replicate_zero, List.append_nil, hs.length_eq] using hfull
  | succ pad ih =>
    by_cases henough : arity c ≤ args.length
    · exact saturated next args cs (pad + 1) ht hs henough he
    · have ht' := (ht.weaken (Nat.le_succ next)).append
        (.cons (.atom (.rigid next) (Nat.lt_succ_self _)) (.nil _))
      obtain ⟨last, h, hr⟩ := ih (next + 1) ht' (List.rel_append hs (.cons (.rigid next) .nil))
        (by simpa only [List.append_assoc, List.singleton_append, ← List.replicate_succ] using he)
      exact ⟨last, h.withBinder next, .etaCode (Nat.lt_of_not_ge henough) hr⟩

theorem choiceLift_of_dynamic_retraction (step : DynamicBalancedRetractionStep)
    (ps : List PairChoice) (fuel : Nat) : ChoiceLiftAt ps fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro world hadm next t c args cs pad ht hargs hp hs hw
    cases hp with
    | rigid a => exact ⟨next, _, .atom (by intro i he; cases he)⟩
    | sectionCode a => exact ⟨next, _, .atom (by intro i he; cases he)⟩
    | constructorCode =>
      cases hs with
      | nil => exact ⟨_, _, genericA_head next⟩
      | @cons x c xs cs hx hxs =>
        change Within fuel (.ofTerm (PairChoice.joinTerm ps)) (c :: (cs ++ List.replicate pad .top)) at hw
        obtain ⟨choice, _, cost, hcost, hr⟩ := pair_choice_head_cost ps hw
        let world' := world.choose next choice
        have hworld (a : Nat) (ha : a < next) : world' a = world a := by
          exact world.choose_agree choice ha
        have hadm' : world'.Admissible := by
          intro a
          by_cases he : a = next
          · simpa only [world', PairCodes.choose, he, ite_true] using choice.codes_admissible
          · simpa only [world', PairCodes.choose, he, ite_false] using hadm a
        have hshape : world' next = choice.codes := by simp [world', PairCodes.choose]
        have hretract : ChoiceCode ps world' (.atom (.retract next)) (.ofTerm choice.retractionTerm) := by
          simpa only [hshape, PairChoice.codes] using ChoiceCode.retract (ps := ps) (world := world') next
        have hsec : ChoiceCode ps world' (.atom (.sec next)) (.ofTerm choice.sectionTerm) := by
          simpa only [hshape, PairChoice.codes] using ChoiceCode.sectionCode (ps := ps) (world := world') next
        have hscope : LiveStack (next + 1) (.atom (.retract next) :: .atom (.sec next) :: xs) :=
          .cons (.atom _ (Nat.lt_succ_self _))
            (.cons (.atom _ (Nat.lt_succ_self _)) (hargs.tail.weaken (Nat.le_succ _)))
        obtain ⟨last, head, he⟩ := ih cost hcost world' hadm' (next + 1) x c _ _ pad
          (hargs.head.weaken (Nat.le_succ _)) hscope (hx.change_world hargs.head hworld)
          (.cons hretract (.cons hsec (ChoiceCode.change_world_stack hxs hargs.tail hworld))) hr
        exact ⟨last, head, genericA_apply_head he⟩
    | retract a =>
      cases hs with
      | nil => exact ⟨next, _, .atom (by intros; rfl)⟩
      | @cons x c xs cs hx hxs =>
        change Within fuel (world a).1 (c :: (cs ++ List.replicate pad .top)) at hw
        classical
        by_cases hlit : ∃ y : Expr 0, x = .app (.atom (.sec a)) y
        · obtain ⟨y, rfl⟩ := hlit
          cases hx with
          | app hf hy =>
            cases hf
            have hscope : LiveAt next y := by
              have h := hargs.head
              cases h with
              | app _ hy => exact hy
            obtain ⟨cost, hcost, hrun⟩ := admissible_cancel_head_cost _ _ (hadm a) hw
            obtain ⟨last, h, he⟩ := ih cost hcost world hadm next _ _ xs cs pad
              hscope hargs.tail hy hxs hrun
            have hc := (retract_section_head a next last y xs h).mpr he
            cases hc with
            | app hc => exact ⟨last, h, hc⟩
        by_cases hmis : ∃ mid h, Exposes next x [] mid h ∧ ¬ h.matches a
        · obtain ⟨mid, h, he, hn⟩ := hmis
          exact ⟨mid, .top, .mismatch he hn⟩
        by_cases hbad : ∃ (mid : Nat) (z : List Nat) (payload : Expr 0)
            (fields : List (Expr 0)) (i : Nat) (arg : Expr 0) (name last : Nat),
            Exposes next x [] mid ⟨z, some (.sec a), payload :: fields⟩ ∧
            fields.length = z.length ∧ fields[i]? = some arg ∧ z[i]? = some name ∧
            BadForward mid (arg.round (z.filter (· != name))) name last
        · obtain ⟨mid, z, payload, fields, i, arg, name, last, he, hl, hf, hn, hb⟩ := hbad
          exact ⟨last, .top, .forwarding he hl hf hn hb⟩
        obtain ⟨arity, cost, hcost, hrun⟩ := admissible_head_argument_cost _ _ (hadm a) hw
        have he := ih cost hcost world hadm next x c [] [] arity hargs.head (.nil _) hx .nil hrun
        have hname : a < next := by cases ht with | atom _ ht => exact ht
        apply step ps fuel ih world hadm next a x c xs cs pad hname hargs.head hargs.tail hx hxs
          (fun y hy => hlit ⟨y, hy⟩) ⟨he, ?_, ?_⟩ hw
        · intro last h hr
          by_contra hn
          exact hmis ⟨last, h, hr, hn⟩
        · rintro mid z payload fields i arg name hr hl hf hn ⟨last, hb⟩
          exact hbad ⟨mid, z, payload, fields, i, arg, name, last, hr, hl, hf, hn, hb⟩
    | app hf hx =>
      cases ht with
      | app htf htx =>
        cases hw with
        | app h =>
          obtain ⟨last, head, hr⟩ := ih _ (Nat.lt_succ_self _) world hadm next _ _ _ _ pad
            htf (.cons htx hargs) hf (.cons hx hs) h
          exact ⟨last, head, .app hr⟩
    | code c =>
      generalize hfull : cs ++ List.replicate pad .top = full at hw
      have he := hfull.symm
      clear hfull
      cases hw with
      | top => exact ⟨next, .top, .top⟩
      | app h =>
        obtain ⟨last, head, hr⟩ := ih _ (Nat.lt_succ_self _) world hadm next _ _ _ _ pad
          (.code _) (.cons (.code _) hargs) (.code _) (.cons (.code _) hs)
          (by simpa only [he, List.cons_append] using h)
        exact ⟨last, head, .codeApp hr⟩
      | s h =>
        refine pad_choice_code .s _ (by simp [arity]) ?_ pad next hargs hs he
        intro next args cs pad hargs hs hlen he
        rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hg, ⟨⟩ | ⟨hx, hs⟩⟩⟩ <;> try (simp [arity] at hlen)
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, rfl, he⟩ := he
        obtain ⟨last, h, hrun⟩ := ih _ (Nat.lt_succ_self _) world hadm next _ _ _ _ pad
          (.app (.app hargs.head hargs.tail.tail.head) (.app hargs.tail.head hargs.tail.tail.head)) hargs.tail.tail.tail
           (.app (.app hf hx) (.app hg hx)) hs (by simpa only [he] using h)
        exact ⟨last, h, .s hrun⟩
      | k h =>
        refine pad_choice_code .k _ (by simp [arity]) ?_ pad next hargs hs he
        intro next args cs pad hargs hs hlen he
        rcases hs with ⟨⟩ | ⟨hx, ⟨⟩ | ⟨_, hs⟩⟩ <;> try (simp [arity] at hlen)
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, he⟩ := he
        obtain ⟨last, h, hrun⟩ := ih _ (Nat.lt_succ_self _) world hadm next _ _ _ _ pad
          hargs.head hargs.tail.tail
           hx hs (by simpa only [he] using h)
        exact ⟨last, h, .k hrun⟩
      | i h =>
        refine pad_choice_code .ident _ (by simp [arity]) ?_ pad next hargs hs he
        intro next args cs pad hargs hs hlen he
        rcases hs with ⟨⟩ | ⟨hx, hs⟩ <;> try (simp [arity] at hlen)
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, he⟩ := he
        obtain ⟨last, h, hrun⟩ := ih _ (Nat.lt_succ_self _) world hadm next _ _ _ _ pad
          hargs.head hargs.tail
           hx hs (by simpa only [he] using h)
        exact ⟨last, h, .i hrun⟩
      | b h =>
        refine pad_choice_code .compose _ (by simp [arity]) ?_ pad next hargs hs he
        intro next args cs pad hargs hs hlen he
        rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hg, ⟨⟩ | ⟨hx, hs⟩⟩⟩ <;> try (simp [arity] at hlen)
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, rfl, he⟩ := he
        obtain ⟨last, h, hrun⟩ := ih _ (Nat.lt_succ_self _) world hadm next _ _ _ _ pad
          (.app hargs.head (.app hargs.tail.head hargs.tail.tail.head)) hargs.tail.tail.tail
           (.app hf (.app hg hx)) hs (by simpa only [he] using h)
        exact ⟨last, h, .b hrun⟩
      | w h =>
        refine pad_choice_code .copy _ (by simp [arity]) ?_ pad next hargs hs he
        intro next args cs pad hargs hs hlen he
        rcases hs with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hx, hs⟩⟩ <;> try (simp [arity] at hlen)
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, he⟩ := he
        obtain ⟨last, h, hrun⟩ := ih _ (Nat.lt_succ_self _) world hadm next _ _ _ _ pad
          (.app (.app hargs.head hargs.tail.head) hargs.tail.head) hargs.tail.tail
           (.app (.app hf hx) hx) hs (by simpa only [he] using h)
        exact ⟨last, h, .w hrun⟩
      | j_left h =>
        refine pad_choice_code .j _ (by simp [arity]) ?_ pad next hargs hs he
        intro next args cs pad hargs hs hlen he
        rcases hs with ⟨⟩ | ⟨hx, ⟨⟩ | ⟨_, hs⟩⟩ <;> try (simp [arity] at hlen)
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, he⟩ := he
        obtain ⟨last, h, hrun⟩ := ih _ (Nat.lt_succ_self _) world hadm next _ _ _ _ pad
          hargs.head hargs.tail.tail
           hx hs (by simpa only [he] using h)
        exact ⟨last, h, .jLeft hrun⟩
      | j_right h =>
        refine pad_choice_code .j _ (by simp [arity]) ?_ pad next hargs hs he
        intro next args cs pad hargs hs hlen he
        rcases hs with ⟨⟩ | ⟨_, ⟨⟩ | ⟨hy, hs⟩⟩ <;> try (simp [arity] at hlen)
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, he⟩ := he
        obtain ⟨last, h, hrun⟩ := ih _ (Nat.lt_succ_self _) world hadm next _ _ _ _ pad
          hargs.tail.head hargs.tail.tail
           hy hs (by simpa only [he] using h)
        exact ⟨last, h, .jRight hrun⟩

theorem finite_choice_dominance_of_dynamic_retraction (step : DynamicBalancedRetractionStep) :
    FiniteChoiceDominance := by
  intro m ps h
  let code := Code.ofTerm (PairChoice.joinTerm ps)
  let world : PairCodes := fun _ => (.bot, .bot)
  have hadm : world.Admissible := by
    intro a
    apply (Algebra.admissible_iff _ _).mpr
    intro x
    change app (⊥ : Behavior) _ ≤ x
    rw [bot_apply]
    exact _root_.bot_le
  have hproj : ChoiceCode ps world (m.insert genericA) (m.compile code) := by
    clear h
    induction m with
    | code c => exact .code c
    | a => exact .constructorCode
    | app _ _ hf hx => exact .app hf hx
  obtain ⟨pad, hpad⟩ := h
  obtain ⟨fuel, hw⟩ := hpad.bounded
  change Converges (m.insert genericA).nameBound (m.insert genericA)
  rw [SKJA.insert_generic_closed]
  exact choiceLift_of_dynamic_retraction step ps fuel world hadm 0 _ _ [] [] pad
    (LiveAt.of_bound m.insert_generic_closed.le) (.nil _) hproj .nil hw

theorem closed_adequacy_of_dynamic_retraction (step : DynamicBalancedRetractionStep) (m : SKJA) :
    Observes (m.insert genericA) ↔ Observation.Converges (m.compile (.ofTerm .aConstructor)) :=
  closed_adequacy_of_finite_choice (finite_choice_dominance_of_dynamic_retraction step) m

theorem dominance_of_dynamic_retraction (step : DynamicBalancedRetractionStep) : Dominance := by
  intro f xs r sec hadm hpos
  obtain ⟨r, rfl⟩ : ∃ c : Code, ofCode c = r := Quotient.inductionOn r (fun c => ⟨c, rfl⟩)
  obtain ⟨sec, rfl⟩ : ∃ c : Code, ofCode c = sec := Quotient.inductionOn sec (fun c => ⟨c, rfl⟩)
  let world : PairCodes := fun _ => (r, sec)
  let c : Code := .app (.app (.ofTerm f) r) sec
  let cs := xs.map Code.ofTerm
  have hscope : LiveStack 1 (xs.map (fun x => .code (.ofTerm x))) := by
    intro t ht
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
    exact .code _
  have hs : List.Forall₂ (ChoiceCode [] world) (xs.map (fun x => .code (.ofTerm x))) cs := by
    clear hpos hscope
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (.code _) ih
  have hprobe : Probe c cs := by
    apply (converges_applyArgs _ _).mp
    apply (Behavior.converges_iff_ne_bot _).mpr
    rw [ofCode_applyArgs]
    change applyList (app (app (ofCode (.ofTerm f)) (ofCode r)) (ofCode sec)) (cs.map ofCode) ≠ ⊥
    simpa only [cs, List.map_map, Function.comp_def, ← Behavior.denote_eq] using hpos
  obtain ⟨pad, hpad⟩ := hprobe
  obtain ⟨fuel, hw⟩ := hpad.bounded
  exact choiceLift_of_dynamic_retraction step [] fuel world (fun _ => hadm) 1 _ c _ cs pad
    (.app (.app (.code _) (.atom (.retract 0) (by decide))) (.atom (.sec 0) (by decide))) hscope
    (.app (.app (.code _) (.retract 0)) (.sectionCode 0)) hs hw

end Hstar.GenericABind
