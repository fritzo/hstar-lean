module

public import Hstar.GenericABind.Scoped
import Mathlib.Data.Nat.Basic

/-! Renumbering a finite run preserves observations. The renumbering
fixes the live names of the initial state and can move the fresh supply. -/

@[expose] public section

namespace Hstar.GenericABind

def Atom.relabel (ρ : Nat → Nat) : Atom → Atom
  | .rigid a => .rigid (ρ a)
  | .retract a => .retract (ρ a)
  | .sec a => .sec (ρ a)

theorem Atom.relabel_injective {ρ : Nat → Nat} (hinj : Function.Injective ρ) :
    Function.Injective (Atom.relabel ρ) := by
  intro a b h
  cases a <;> cases b <;> simp only [Atom.relabel] at h <;>
    first | exact congrArg _ (hinj (by simpa using h)) | cases h

def Expr.relabel (ρ : Nat → Nat) {n : Nat} : Expr n → Expr n
  | .atom a => .atom (a.relabel ρ)
  | .app f x => .app (f.relabel ρ) (x.relabel ρ)
  | .join f x => .join (f.relabel ρ) (x.relabel ρ)
  | .lam b => .lam (b.relabel ρ)
  | .bind b => .bind (b.relabel ρ)
  | .var i => .var i
  | .code c => .code c

theorem Expr.relabel_rename {n m : Nat} (ρ : Nat → Nat) (t : Expr n) (σ : Fin n → Fin m) :
    (t.rename σ).relabel ρ = (t.relabel ρ).rename σ := by
  induction t generalizing m with
  | var | code | atom => rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [rename, relabel, hf, hx]
  | lam _ h | bind _ h => simp only [rename, relabel, h]

private theorem Expr.relabel_liftSub {n m : Nat} (ρ : Nat → Nat) (σ : Fin n → Expr m)
    (i : Fin (n + 1)) :
    (liftSub σ i).relabel ρ = liftSub (fun j => (σ j).relabel ρ) i :=
  Fin.cases rfl (fun j => relabel_rename ρ (σ j) Fin.succ) i

theorem Expr.relabel_subst {n m : Nat} (ρ : Nat → Nat) (t : Expr n) (σ : Fin n → Expr m) :
    (t.subst σ).relabel ρ = (t.relabel ρ).subst (fun i => (σ i).relabel ρ) := by
  induction t generalizing m with
  | var | code | atom => rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [subst, relabel, hf, hx]
  | lam _ h =>
    simp only [subst, relabel, h]
    congr 2
    exact funext (relabel_liftSub ρ σ)
  | bind _ h =>
    simp only [subst, relabel, h]
    congr 2
    funext i
    rw [relabel_liftSub]
    congr 1
    exact funext (relabel_liftSub ρ σ)

theorem Expr.relabel_beta (ρ : Nat → Nat) (t : Expr 1) (x : Expr 0) :
    (t.beta x).relabel ρ = (t.relabel ρ).beta (x.relabel ρ) :=
  relabel_subst ρ t _

theorem Expr.relabel_openPair (ρ : Nat → Nat) (t : Expr 2) (a : Nat) :
    (t.openPair a).relabel ρ = (t.relabel ρ).openPair (ρ a) := by
  rw [openPair, openPair, relabel_subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem Expr.relabel_round {n : Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (t : Expr n) (ns : List Nat) :
    (t.round ns).relabel ρ = (t.relabel ρ).round (ns.map ρ) := by
  induction t with
  | var | code => rfl
  | atom a =>
    cases a with
    | rigid a =>
      have he : ρ a ∈ ns.map ρ ↔ a ∈ ns := by
        simp only [List.mem_map]
        exact ⟨fun ⟨b, hb, he⟩ => (inj he) ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
      by_cases ha : a ∈ ns <;> simp [round, relabel, Atom.relabel, he, ha]
    | sec | retract => rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [round, relabel, hf, hx]
  | lam _ h | bind _ h => simp only [round, relabel, h]

theorem LiveAt.relabel_eq {n next : Nat} {t : Expr n} (ht : LiveAt next t)
    {ρ : Nat → Nat} (hρ : ∀ i < next, ρ i = i) :
    t.relabel ρ = t := by
  induction ht with
  | var | code => rfl
  | atom a ha => cases a <;> exact congrArg _ (congrArg _ (hρ _ ha))
  | app _ _ hf hx | join _ _ hf hx => simp only [Expr.relabel, hf, hx]
  | lam _ hb | bind _ hb => simp only [Expr.relabel, hb]

def Head.relabel (ρ : Nat → Nat) (h : Head) : Head :=
  ⟨h.binders.map ρ, h.atom.map (Atom.relabel ρ), h.args.map (Expr.relabel ρ)⟩

theorem Head.relabel_withBinder (ρ : Nat → Nat) (h : Head) (a : Nat) :
    (h.withBinder a).relabel ρ = (h.relabel ρ).withBinder (ρ a) := rfl

private theorem relabel_option_eq {ρ : Nat → Nat} (hinj : Function.Injective ρ)
    (x : Option Atom) (a : Atom) : x.map (Atom.relabel ρ) = some (a.relabel ρ) ↔ x = some a := by
  cases x with
  | none => simp
  | some b => simp only [Option.map_some, Option.some.injEq, (Atom.relabel_injective hinj).eq_iff]

private theorem Head.relabel_matches {ρ : Nat → Nat} (hinj : Function.Injective ρ) (h : Head) (a : Nat) :
    (h.relabel ρ).matches (ρ a) ↔ h.matches a := by
  have he := relabel_option_eq hinj h.atom (.sec a)
  change (h.atom.map (Atom.relabel ρ) = some (.sec (ρ a)) ↔ _) at he
  simp only [Head.matches, Head.relabel, List.length_map, he]

private theorem Head.relabel_rigid {ρ : Nat → Nat} (hinj : Function.Injective ρ) (h : Head) (a : Nat) :
    (h.relabel ρ).atom = some (.rigid (ρ a)) ↔ h.atom = some (.rigid a) :=
  relabel_option_eq hinj h.atom (.rigid a)

private theorem filter_relabel {ρ : Nat → Nat} (hinj : Function.Injective ρ) (ns : List Nat) (a : Nat) :
    (ns.map ρ).filter (· != ρ a) = (ns.filter (· != a)).map ρ := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    by_cases he : x = a
    · simp [he, ih]
    · have hn : ρ x ≠ ρ a := fun h => he (hinj h)
      simp [he, ih, hn]

theorem Exposes.advance {next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) : next ≤ last := by
  refine Exposes.rec (motive_1 := fun next _ _ last _ _ => next ≤ last)
    (motive_2 := fun next _ _ last _ => next ≤ last)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  all_goals intros; omega

theorem BadForward.advance {next last a : Nat} {t : Expr 0} (run : BadForward next t a last) :
    next ≤ last := by
  refine BadForward.rec (motive_1 := fun next _ _ last _ _ => next ≤ last)
    (motive_2 := fun next _ _ last _ => next ≤ last)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  all_goals intros; omega

private def Sequential (ρ : Nat → Nat) (next last : Nat) : Prop :=
  ∀ i, next ≤ i → i < last → ρ (i + 1) = ρ i + 1

private theorem Sequential.inner {ρ : Nat → Nat} {next last start stop : Nat}
    (h : Sequential ρ next last) (hs : next ≤ start) (he : stop ≤ last) :
    Sequential ρ start stop := fun i hi hj => h i (Nat.le_trans hs hi) (Nat.lt_of_lt_of_le hj he)

theorem Exposes.relabel {next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) (ρ : Nat → Nat) (hinj : Function.Injective ρ)
    (hρ : ∀ i, next ≤ i → i < last → ρ (i + 1) = ρ i + 1) :
    Exposes (ρ next) (t.relabel ρ) (xs.map (Expr.relabel ρ)) (ρ last) (h.relabel ρ) := by
  refine Exposes.rec (motive_1 := fun next t xs last h _ => Sequential ρ next last →
    Exposes (ρ next) (t.relabel ρ) (xs.map (Expr.relabel ρ)) (ρ last) (h.relabel ρ))
    (motive_2 := fun next t a last _ => Sequential ρ next last →
      BadForward (ρ next) (t.relabel ρ) (ρ a) (ρ last))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run hρ
  · intros; exact .top
  · intro _ a args ha _
    refine .atom ?_
    intro i he
    cases a with
    | rigid | sec => cases he
    | retract j => rw [ha j rfl]; rfl
  · intros; exact .app (by apply_assumption; assumption)
  · intros; exact .codeApp (by apply_assumption; assumption)
  · intros; exact .s (by apply_assumption; assumption)
  · intros; exact .k (by apply_assumption; assumption)
  · intros; exact .i (by apply_assumption; assumption)
  · intros; exact .b (by apply_assumption; assumption)
  · intros; exact .w (by apply_assumption; assumption)
  · intros; exact .jLeft (by apply_assumption; assumption)
  · intros; exact .jRight (by apply_assumption; assumption)
  · intros; exact .joinLeft (by apply_assumption; assumption)
  · intros; exact .joinRight (by apply_assumption; assumption)
  · intro next c args last h hlen hr ih hs
    rw [Head.relabel_withBinder]
    refine .etaCode (by simpa only [List.length_map] using hlen) ?_
    have he := ih (hs.inner (Nat.le_succ _) le_rfl)
    rw [hs next le_rfl (Nat.lt_of_succ_le hr.advance)] at he
    simpa only [List.map_append, List.map_cons, List.map_nil, Expr.relabel, Atom.relabel] using he
  · intro _ t x _ _ _ _ ih hs
    exact .beta (by simpa only [Expr.relabel_beta] using ih hs)
  · intro next _ _ _ hr ih hs
    rw [Head.relabel_withBinder]
    apply Exposes.lambda
    have he := ih (hs.inner (Nat.le_succ _) le_rfl)
    rw [hs next le_rfl (Nat.lt_of_succ_le hr.advance), Expr.relabel_beta] at he
    exact he
  · intro next _ _ _ _ hr ih hs
    apply Exposes.bind
    have he := ih (hs.inner (Nat.le_succ _) le_rfl)
    rw [hs next le_rfl (Nat.lt_of_succ_le hr.advance), Expr.relabel_openPair] at he
    exact he
  · intro _ a _ _ _ h _ hm ih hs
    exact .mismatch (ih hs) (fun ht => hm ((h.relabel_matches hinj a).mp ht))
  · intro _ _ _ _ _ _ z x fields _ hr hlen hp iht ihp hs
    have ht := iht (hs.inner le_rfl hp.advance)
    have he := ihp (hs.inner hr.advance le_rfl)
    rw [Expr.relabel_round hinj] at he
    exact .payload ht (by simpa only [List.length_map] using hlen) he
  · intro _ _ _ _ _ _ z _ fields i arg a hr hlen hi ha hb iht ihb hs
    have ht := iht (hs.inner le_rfl hb.advance)
    have hf := ihb (hs.inner hr.advance le_rfl)
    rw [Expr.relabel_round hinj, ← filter_relabel hinj] at hf
    exact .forwarding (i := i) ht (by simpa only [List.length_map] using hlen)
      (by simp [List.getElem?_map, hi]) (by simp [List.getElem?_map, ha]) hf
  · intro _ _ a _ h _ hm ih hs
    refine .mismatch (ih hs) ?_
    rcases hm with hm | hm
    · exact Or.inl (fun he => hm ((h.relabel_rigid hinj a).mp he))
    · exact Or.inr (by simpa only [Head.relabel, List.length_map] using hm)
  · intro _ _ a _ _ h i arg b hr ha hl hi hb hf iht ihf hs
    have ht := iht (hs.inner le_rfl hf.advance)
    have hfield := ihf (hs.inner hr.advance le_rfl)
    rw [Expr.relabel_round hinj, ← filter_relabel hinj] at hfield
    exact .field (i := i) ht ((h.relabel_rigid hinj a).mpr ha)
      (by simpa only [Head.relabel, List.length_map] using hl)
      (by simp [Head.relabel, List.getElem?_map, hi])
      (by simp [Head.relabel, List.getElem?_map, hb]) hfield

private def swapBlocks (base left right i : Nat) : Nat :=
  if i < base then i else if i < base + left then i + right
  else if i < base + left + right then i - left else i

private theorem swapBlocks_injective (base left right : Nat) :
    Function.Injective (swapBlocks base left right) := by
  intro i j h
  unfold swapBlocks at h
  split at h <;> split at h <;> try omega
  all_goals repeat' first | split at h | omega

/-- A live input has the same convergence with any fresh initial supply. -/
theorem converges_rebase {next start : Nat} {t : Expr 0}
    (hnext : LiveAt next t) (hstart : LiveAt start t) (h : Converges next t) :
    Converges start t := by
  obtain ⟨last, head, run⟩ := h
  have hlast := run.advance
  by_cases hle : next ≤ start
  · let ρ := swapBlocks next (last - next + 1) (start - next)
    have hshift (i : Nat) (hi : next ≤ i) (hj : i ≤ last) : ρ i = i + (start - next) := by
      unfold ρ swapBlocks
      split <;> try omega
      split <;> omega
    have hr := run.relabel ρ (swapBlocks_injective _ _ _) (fun i hi hj => by
      rw [hshift i hi (Nat.le_of_lt hj), hshift (i + 1) (by omega) (by omega)]
      omega)
    have hfix := hnext.relabel_eq (ρ := ρ) (fun i hi => by simp [ρ, swapBlocks, hi])
    rw [hshift next le_rfl hlast, hfix, Nat.add_sub_of_le hle] at hr
    exact ⟨_, _, hr⟩
  · have hle' : start ≤ next := by omega
    let ρ := swapBlocks start (next - start) (last - next + 1)
    have hshift (i : Nat) (hi : next ≤ i) (hj : i ≤ last) : ρ i = i - (next - start) := by
      unfold ρ swapBlocks
      split <;> try omega
      split <;> try omega
      split <;> omega
    have hr := run.relabel ρ (swapBlocks_injective _ _ _) (fun i hi hj => by
      rw [hshift i hi (Nat.le_of_lt hj), hshift (i + 1) (by omega) (by omega)]
      omega)
    have hfix := hstart.relabel_eq (ρ := ρ) (fun i hi => by simp [ρ, swapBlocks, hi])
    rw [hshift next le_rfl hlast, hfix, show next - (next - start) = start by omega] at hr
    exact ⟨_, _, hr⟩

theorem converges_rebase_iff {next start : Nat} {t : Expr 0}
    (hnext : LiveAt next t) (hstart : LiveAt start t) :
    Converges next t ↔ Converges start t :=
  ⟨converges_rebase hnext hstart, converges_rebase hstart hnext⟩

end Hstar.GenericABind
