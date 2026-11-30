module

public import Hstar.GenericABind.Scoped

/-! Executable bounded search for finite generic head and forwarding witnesses.
Fuel bounds the depth of each branch, and the complexity allowance bounds
the size of each inspected configuration. -/

@[expose] public section

namespace Hstar.GenericABind

open Observation (Code)

structure Exposure (next : Nat) (t : Expr 0) (args : List (Expr 0)) where
  last : Nat
  head : Head
  run : Exposes next t args last head

structure Defect (next : Nat) (t : Expr 0) (name : Nat) where
  last : Nat
  run : BadForward next t name last

def codeSize : Code → Nat
  | .app f x => 1 + codeSize f + codeSize x
  | _ => 1

def exprSize : {n : Nat} → Expr n → Nat
  | _, .app f x | _, .join f x => 1 + exprSize f + exprSize x
  | _, .lam b | _, .bind b => 1 + exprSize b
  | _, .code c => codeSize c
  | _, _ => 1

def configurationSize (t : Expr 0) (args : List (Expr 0)) : Nat :=
  args.foldl (fun size x => size + exprSize x) (exprSize t)


def fieldIndices (names : List Nat) (fields : List (Expr 0)) :
    List { i : Nat // i < names.length ∧ i < fields.length } :=
  (List.finRange (min names.length fields.length)).map fun (i : Fin (min names.length fields.length)) =>
    ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left ..),
      Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right ..)⟩

private theorem mem_fieldIndices {names : List Nat} {fields : List (Expr 0)} {i : Nat}
    (hn : i < names.length) (hf : i < fields.length) :
    ⟨i, hn, hf⟩ ∈ fieldIndices names fields := by
  unfold fieldIndices
  apply List.mem_map.mpr
  exact ⟨⟨i, Nat.lt_min.mpr ⟨hn, hf⟩⟩, List.mem_finRange _, rfl⟩

mutual

def searchExposures (complexity : Nat) : (fuel next : Nat) → (t : Expr 0) →
    (args : List (Expr 0)) → List (Exposure next t args)
  | 0, _, _, _ => []
  | fuel + 1, next, t, args =>
    if configurationSize t args ≤ complexity then
      match t, args with
      | .var i, _ => Fin.elim0 i
      | .app f x, args => (searchExposures complexity fuel next f (x :: args)).map
          fun e => ⟨e.last, e.head, .app e.run⟩
      | .code (.app f x), args => (searchExposures complexity fuel next (.code f) (.code x :: args)).map
          fun e => ⟨e.last, e.head, .codeApp e.run⟩
      | .code .top, _ => [⟨next, .top, .top⟩]
      | .code .bot, _ => []
      | .code .s, f :: g :: x :: args =>
          (searchExposures complexity fuel next ((f.app x).app (g.app x)) args).map
            fun e => ⟨e.last, e.head, .s e.run⟩
      | .code .k, x :: y :: args => (searchExposures complexity fuel next x args).map
          fun e => ⟨e.last, e.head, .k e.run⟩
      | .code .ident, x :: args => (searchExposures complexity fuel next x args).map
          fun e => ⟨e.last, e.head, .i e.run⟩
      | .code .compose, f :: g :: x :: args =>
          (searchExposures complexity fuel next (f.app (g.app x)) args).map
            fun e => ⟨e.last, e.head, .b e.run⟩
      | .code .copy, f :: x :: args =>
          (searchExposures complexity fuel next ((f.app x).app x) args).map
            fun e => ⟨e.last, e.head, .w e.run⟩
      | .code .j, x :: y :: args =>
          (searchExposures complexity fuel next x args).map (fun e => ⟨e.last, e.head, .jLeft e.run⟩) ++
          (searchExposures complexity fuel next y args).map (fun e => ⟨e.last, e.head, .jRight e.run⟩)
      | .code c, args =>
          if short : args.length < arity c then
            (searchExposures complexity fuel (next + 1) (.code c) (args ++ [.atom (.rigid next)])).map
              fun e => ⟨e.last, e.head.withBinder next, .etaCode short e.run⟩
          else []
      | .join x y, args =>
          (searchExposures complexity fuel next x args).map (fun e => ⟨e.last, e.head, .joinLeft e.run⟩) ++
          (searchExposures complexity fuel next y args).map (fun e => ⟨e.last, e.head, .joinRight e.run⟩)
      | .lam body, x :: args => (searchExposures complexity fuel next (body.beta x) args).map
          fun e => ⟨e.last, e.head, .beta e.run⟩
      | .lam body, [] =>
          (searchExposures complexity fuel (next + 1) (body.beta (.atom (.rigid next))) []).map
            fun e => ⟨e.last, e.head.withBinder next, .lambda e.run⟩
      | .bind body, args => (searchExposures complexity fuel (next + 1) (body.openPair next) args).map
          fun e => ⟨e.last, e.head, .bind e.run⟩
      | .atom (.retract a), x :: args =>
          (searchExposures complexity fuel next x []).flatMap fun e =>
            match he : e.head with
            | ⟨z, some (.sec b), p :: fields⟩ =>
              if hab : b = a then
                if hlen : fields.length = z.length then
                  have run : Exposes next x [] e.last ⟨z, some (.sec a), p :: fields⟩ :=
                    hab ▸ he ▸ e.run
                  (searchExposures complexity fuel e.last (p.round z) args).map
                    (fun q => ⟨q.last, q.head, .payload run hlen q.run⟩) ++
                  (fieldIndices z fields).flatMap (fun ⟨i, hn, hf⟩ =>
                    (searchDefects complexity fuel e.last
                      (fields[i].round (z.filter (· != z[i]))) z[i]).map
                        fun d => ⟨d.last, .top, .forwarding run hlen
                          (List.getElem?_eq_getElem hf) (List.getElem?_eq_getElem hn) d.run⟩)
                else [⟨e.last, .top, .mismatch e.run (by
                  simp only [he, Head.matches, List.length_cons, Nat.add_right_cancel_iff]
                  exact fun h => hlen h.2)⟩]
              else [⟨e.last, .top, .mismatch e.run (by
                simp [he, Head.matches, hab])⟩]
            | h => if hm : h.atom = some (.sec a) ∧ h.args.length = h.binders.length + 1 then [] else [⟨e.last, .top, .mismatch e.run (he ▸ hm)⟩]
      | .atom (.retract a), [] => [⟨next, ⟨[], some (.retract a), []⟩, .atom (by intros; rfl)⟩]
      | .atom (.rigid a), args =>
          [⟨next, ⟨[], some (.rigid a), args⟩, .atom (by intro i h; cases h)⟩]
      | .atom (.sec a), args =>
          [⟨next, ⟨[], some (.sec a), args⟩, .atom (by intro i h; cases h)⟩]
    else []

def searchDefects (complexity : Nat) : (fuel next : Nat) → (t : Expr 0) →
    (name : Nat) → List (Defect next t name)
  | 0, _, _, _ => []
  | fuel + 1, next, t, name =>
    (searchExposures complexity fuel next t []).flatMap fun e =>
      if ha : e.head.atom = some (.rigid name) then
        if hlen : e.head.args.length = e.head.binders.length then
          (fieldIndices e.head.binders e.head.args).flatMap fun ⟨i, hn, hf⟩ =>
            let a := e.head.binders[i]
            (searchDefects complexity fuel e.last
              (e.head.args[i].round (e.head.binders.filter (· != a))) a).map
                fun d => ⟨d.last, .field e.run ha hlen
                  (List.getElem?_eq_getElem hf) (List.getElem?_eq_getElem hn) d.run⟩
        else [⟨e.last, .mismatch e.run (Or.inr hlen)⟩]
      else [⟨e.last, .mismatch e.run (Or.inl ha)⟩]

end

/-- A fixed witness is present at every sufficiently large pair of bounds. -/
def EventuallySearch (p : Nat → Nat → Prop) : Prop :=
  ∃ minFuel minComplexity, ∀ fuel complexity, minFuel ≤ fuel → minComplexity ≤ complexity →
    p fuel complexity

private theorem EventuallySearch.both {p q : Nat → Nat → Prop}
    (hp : EventuallySearch p) (hq : EventuallySearch q) :
    EventuallySearch (fun fuel complexity => p fuel complexity ∧ q fuel complexity) := by
  obtain ⟨fp, cp, hp⟩ := hp
  obtain ⟨fq, cq, hq⟩ := hq
  exact ⟨max fp fq, max cp cq, fun f c hf hc =>
    ⟨hp f c (Nat.le_trans (Nat.le_max_left ..) hf) (Nat.le_trans (Nat.le_max_left ..) hc),
      hq f c (Nat.le_trans (Nat.le_max_right ..) hf) (Nat.le_trans (Nat.le_max_right ..) hc)⟩⟩

private theorem EventuallySearch.step {p q : Nat → Nat → Prop}
    (hp : EventuallySearch p) {size : Nat}
    (step : ∀ f c, size ≤ c → p f c → q (f + 1) c) : EventuallySearch q := by
  obtain ⟨f, c, hp⟩ := hp
  refine ⟨f + 1, max size c, ?_⟩
  intro fuel complexity hf hc
  cases fuel with
  | zero => omega
  | succ fuel =>
    exact step fuel complexity (Nat.le_trans (Nat.le_max_left ..) hc)
      (hp fuel complexity (by omega) (Nat.le_trans (Nat.le_max_right ..) hc))

private theorem EventuallySearch.start {q : Nat → Nat → Prop} {size : Nat}
    (step : ∀ f c, size ≤ c → q (f + 1) c) : EventuallySearch q :=
  (show EventuallySearch (fun _ _ => True) from ⟨0, 0, fun _ _ _ _ => trivial⟩).step
    (fun f c hc _ => step f c hc)

def Exposure.Found {next last : Nat} {t : Expr 0} {args : List (Expr 0)} {h : Head}
    (run : Exposes next t args last h) : Prop :=
  EventuallySearch (fun fuel complexity => ⟨last, h, run⟩ ∈ searchExposures complexity fuel next t args)

def Defect.Found {next last a : Nat} {t : Expr 0}
    (run : BadForward next t a last) : Prop :=
  EventuallySearch (fun fuel complexity => ⟨last, run⟩ ∈ searchDefects complexity fuel next t a)

private theorem Exposure.Found.step {next last : Nat} {t : Expr 0} {args : List (Expr 0)} {h : Head}
    {run : Exposes next t args last h} {p : Nat → Nat → Prop} (hp : EventuallySearch p)
    (step : ∀ f c, configurationSize t args ≤ c → p f c →
      ⟨last, h, run⟩ ∈ searchExposures c (f + 1) next t args) : Exposure.Found run :=
  EventuallySearch.step hp step

private theorem Exposure.Found.start {next last : Nat} {t : Expr 0} {args : List (Expr 0)} {h : Head}
    {run : Exposes next t args last h}
    (step : ∀ f c, configurationSize t args ≤ c →
      ⟨last, h, run⟩ ∈ searchExposures c (f + 1) next t args) : Exposure.Found run :=
  EventuallySearch.start step

private theorem defectMismatch_found {next last a : Nat} {t : Expr 0} {h : Head}
  {run : Exposes next t [] last h}
    (hmis : h.atom ≠ some (.rigid a) ∨ h.args.length ≠ h.binders.length)
    (ih : Exposure.Found run) : Defect.Found (.mismatch run hmis) := by
  apply EventuallySearch.step ih (size := 0)
  intro fuel complexity _ hr
  rw [searchDefects.eq_2]
  apply List.mem_flatMap.mpr
  refine ⟨_, hr, ?_⟩
  dsimp only
  rcases hmis with h | h
  · simp [h]
  · split <;> simp [*]

private theorem defectField_found {next mid last a i name : Nat} {t arg : Expr 0} {h : Head}
  {run : Exposes next t [] mid h}
    (ha : h.atom = some (.rigid a)) (hlen : h.args.length = h.binders.length)
    (hf : h.args[i]? = some arg) (hn : h.binders[i]? = some name)
    {hb : BadForward mid (arg.round (h.binders.filter (· != name))) name last}
    (ih : Exposure.Found run) (ihb : Defect.Found hb) : Defect.Found (.field run ha hlen hf hn hb) := by
  apply EventuallySearch.step (EventuallySearch.both ih ihb) (size := 0)
  intro fuel complexity _ hr
  rw [searchDefects.eq_2]
  apply List.mem_flatMap.mpr
  refine ⟨_, hr.1, ?_⟩
  dsimp only
  rw [dite_eq_left ha, dite_eq_left hlen]
  apply List.mem_flatMap.mpr
  obtain ⟨hfi, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  obtain ⟨hni, rfl⟩ := List.getElem?_eq_some_iff.mp hn
  exact ⟨_, mem_fieldIndices hni hfi, List.mem_map.mpr ⟨_, hr.2, rfl⟩⟩

theorem Exposes.search_complete {next last : Nat} {t : Expr 0} {args : List (Expr 0)} {h : Head}
    (run : Exposes next t args last h) : Exposure.Found run := by
  refine Exposes.rec (motive_1 := fun _ _ _ _ _ run => Exposure.Found run)
    (motive_2 := fun _ _ _ _ run => Defect.Found run)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  · intro next args
    apply Exposure.Found.start
    intro fuel complexity hc
    rw [searchExposures.eq_5, ite_eq_left hc]
    exact List.mem_cons_self
  · intro next a args h
    apply Exposure.Found.start
    intro fuel complexity hc
    cases a with
    | rigid | sec =>
      rw [searchExposures, ite_eq_left hc]
      exact List.mem_cons_self
    | retract a =>
      have he := h a rfl
      subst args
      rw [searchExposures, ite_eq_left hc]
      exact List.mem_cons_self
  · intro _ _ _ _ _ _ run ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures, ite_eq_left hc]
    exact List.mem_map.mpr ⟨_, hr, rfl⟩
  · intro _ _ _ _ _ _ run ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures, ite_eq_left hc]
    exact List.mem_map.mpr ⟨_, hr, rfl⟩
  · intro _ _ _ _ _ _ _ run ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures, ite_eq_left hc]
    exact List.mem_map.mpr ⟨_, hr, rfl⟩
  · intro _ _ _ _ _ _ run ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures, ite_eq_left hc]
    exact List.mem_map.mpr ⟨_, hr, rfl⟩
  · intro _ _ _ _ _ run ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures, ite_eq_left hc]
    exact List.mem_map.mpr ⟨_, hr, rfl⟩
  · intro _ _ _ _ _ _ _ run ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures, ite_eq_left hc]
    exact List.mem_map.mpr ⟨_, hr, rfl⟩
  · intro _ _ _ _ _ _ run ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures, ite_eq_left hc]
    exact List.mem_map.mpr ⟨_, hr, rfl⟩
  · intro _ _ _ _ _ _ run ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures, ite_eq_left hc]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hr, rfl⟩)
  · intro _ _ _ _ _ _ run ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures, ite_eq_left hc]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hr, rfl⟩)
  · intro _ _ _ _ _ _ run ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures, ite_eq_left hc]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hr, rfl⟩)
  · intro _ _ _ _ _ _ run ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures, ite_eq_left hc]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hr, rfl⟩)
  · intro _ _ _ _ _ short run ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures.eq_13, ite_eq_left hc, dite_eq_left short]
    · exact List.mem_map.mpr ⟨_, hr, rfl⟩
    all_goals (intros; subst_vars; simp [arity] at short)
    all_goals omega
  · intro _ _ _ _ _ _ run ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures, ite_eq_left hc]
    exact List.mem_map.mpr ⟨_, hr, rfl⟩
  · intro _ _ _ _ run ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures, ite_eq_left hc]
    exact List.mem_map.mpr ⟨_, hr, rfl⟩
  · intro _ _ _ _ _ run ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures, ite_eq_left hc]
    exact List.mem_map.mpr ⟨_, hr, rfl⟩

  · intro _ a _ _ _ head run hmis ih
    apply Exposure.Found.step ih
    intro fuel complexity hc hr
    rw [searchExposures.eq_18, ite_eq_left hc]
    apply List.mem_flatMap.mpr
    refine ⟨_, hr, ?_⟩
    obtain ⟨z, a, xs⟩ := head
    cases a with
    | none => simp
    | some a =>
      cases a with
      | rigid | retract => simp
      | sec b =>
        cases xs with
        | nil => simp
        | cons p fields =>
          by_cases hb : b = a
          · subst b
            have hn : fields.length ≠ z.length := fun h => hmis ⟨rfl, by simp [h]⟩
            simp [hn]
          · simp [hb]
  · intro _ _ _ _ _ _ _ _ _ _ run hlen hp ih ihp
    apply Exposure.Found.step (EventuallySearch.both ih ihp)
    intro fuel complexity hc hr
    rw [searchExposures.eq_18, ite_eq_left hc]
    apply List.mem_flatMap.mpr
    refine ⟨_, hr.1, ?_⟩
    simp only [dite_eq_left hlen]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hr.2, rfl⟩)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ run hlen hf hn hb ih ihb
    apply Exposure.Found.step (EventuallySearch.both ih ihb)
    intro fuel complexity hc hr
    rw [searchExposures.eq_18, ite_eq_left hc]
    apply List.mem_flatMap.mpr
    refine ⟨_, hr.1, ?_⟩
    simp only [dite_eq_left hlen]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    obtain ⟨hfi, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    obtain ⟨hni, rfl⟩ := List.getElem?_eq_some_iff.mp hn
    exact ⟨_, mem_fieldIndices hni hfi, List.mem_map.mpr ⟨_, hr.2, rfl⟩⟩
  · intro _ _ _ _ _ _ hmis ih
    exact defectMismatch_found hmis ih
  · intro _ _ _ _ _ _ _ _ _ _ ha hlen hf hn _ ih ihb
    exact defectField_found ha hlen hf hn ih ihb

theorem BadForward.search_complete {next last a : Nat} {t : Expr 0}
    (run : BadForward next t a last) : Defect.Found run := by
  refine BadForward.rec (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ run => Defect.Found run)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  all_goals first
  | exact fun _ => trivial
  | intros; trivial
  | intros next t a last h run hmis _; exact defectMismatch_found hmis run.search_complete
  | intros next t a mid last h i arg name run ha hlen hf hn _ _ ih;
    exact defectField_found ha hlen hf hn run.search_complete ih

/-- A suspended search owns the original scope and continuation. Its
allowances describe one bounded search, with fuel measured per branch. -/
structure HeadSearch where
  next : Nat
  term : Expr 0
  pending : List (Expr 0)
  live : LiveAt next term
  pendingLive : LiveStack next pending
  fuel : Nat
  complexity : Nat

def HeadSearch.inspect (job : HeadSearch) :
    List (Exposure job.next job.term job.pending) :=
  searchExposures job.complexity job.fuel job.next job.term job.pending

/-- Retry the same configuration with increased allowances. The previous
attempt's bounds remain recorded in the old job and in its typed results. -/
def HeadSearch.resume (job : HeadSearch) (fuel complexity : Nat) : HeadSearch :=
  { job with fuel := job.fuel + fuel, complexity := job.complexity + complexity }

theorem HeadSearch.inspect_live (job : HeadSearch)
    (exposure : Exposure job.next job.term job.pending) :
    exposure.head.Live job.next exposure.last :=
  exposure.run.live job.live job.pendingLive

theorem HeadSearch.resume_complete (job : HeadSearch) {last : Nat} {h : Head}
    (run : Exposes job.next job.term job.pending last h) :
    EventuallySearch (fun fuel complexity => ⟨last, h, run⟩ ∈ (job.resume fuel complexity).inspect) := by
  obtain ⟨f, c, found⟩ := run.search_complete
  exact ⟨f, c, fun fuel complexity hf hc =>
    found _ _ (by change f ≤ job.fuel + fuel; omega) (by change c ≤ job.complexity + complexity; omega)⟩

/-- Memoized observations retain the query and the bounds of the
successful attempt, including the full pending continuation. -/
structure HeadSearch.Memo (job : HeadSearch) where
  exposure : Exposure job.next job.term job.pending
  found : exposure ∈ job.inspect

def HeadSearch.memos (job : HeadSearch) : List job.Memo :=
  job.inspect.attach.map (fun ⟨result, found⟩ => ⟨result, found⟩)

inductive HeadSearch.Outcome (job : HeadSearch) where
  | suspended
  | found (memo : job.Memo)

def HeadSearch.attempt (job : HeadSearch) : job.Outcome :=
  match job.memos.head? with
  | none => .suspended
  | some memo => .found memo

/-- A cache hit charges the recorded bounds of the attempt that produced
the witness. The dependent result keeps the original term and stack. -/
def HeadSearch.Memo.reuse {job : HeadSearch} (memo : job.Memo) (fuel complexity : Nat) :
    Option (Exposure job.next job.term job.pending) :=
  if job.fuel ≤ fuel ∧ job.complexity ≤ complexity then some memo.exposure else none

theorem HeadSearch.Memo.reuse_iff {job : HeadSearch} (memo : job.Memo) (fuel complexity : Nat) :
    memo.reuse fuel complexity = some memo.exposure ↔
      job.fuel ≤ fuel ∧ job.complexity ≤ complexity := by
  unfold reuse
  split <;> simp_all

/-- Forwarding checks apply to the entire pending term. -/
def HeadSearch.checkForwarding (job : HeadSearch) (target : Fin job.next) :
    List (Defect job.next (job.pending.foldl Expr.app job.term) target) :=
  searchDefects job.complexity job.fuel job.next (job.pending.foldl Expr.app job.term) target

theorem HeadSearch.resume_forwarding_complete (job : HeadSearch) {target : Fin job.next} {last : Nat}
    (run : BadForward job.next (job.pending.foldl Expr.app job.term) target last) :
    EventuallySearch (fun fuel complexity =>
      ⟨last, run⟩ ∈ (job.resume fuel complexity).checkForwarding target) := by
  obtain ⟨f, c, found⟩ := run.search_complete
  exact ⟨f, c, fun fuel complexity hf hc =>
    found _ _ (by change f ≤ job.fuel + fuel; omega) (by change c ≤ job.complexity + complexity; omega)⟩

/-- A diverging sibling neither witnesses exposure nor prevents the TOP
branch from witnessing a forwarding defect. -/
theorem search_diverging_sibling (next target : Nat) :
    EventuallySearch (fun fuel complexity =>
      (searchExposures complexity fuel next (.join (.code .bot) (.code .top)) []).length > 0 ∧
      (searchDefects complexity fuel next (.join (.code .bot) (.code .top)) target).length > 0) := by
  let t : Expr 0 := .join (.code .bot) (.code .top)
  have hr : Exposes next t [] next .top := .joinRight .top
  have hd : BadForward next t target next := .mismatch hr (.inl (by simp [Head.top]))
  obtain ⟨f, c, found⟩ := EventuallySearch.both hr.search_complete hd.search_complete
  refine ⟨f, c, fun fuel complexity hf hc => ?_⟩
  have h := found fuel complexity hf hc
  exact ⟨List.length_pos_of_mem h.1, List.length_pos_of_mem h.2⟩

end Hstar.GenericABind
