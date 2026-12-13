module

public import Hstar.Oracle.CompletedApplication
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.Semiset
import Mathlib.Data.Nat.Pairing

/-! # Impossibility theorems for unguarded and self-quoting extensional codes

Two model-independent obstructions on `Observation.Completion`:

1. `no_completed_qapp`: No flat `quote : Completion → Completion` (even just
   `¬ quote BOT ≤ quote I`) can have a continuous `qapp : Completion` satisfying
   `qapp (quote f) (quote x) = quote (f x)` for all `f, x : Completion`.
   Thus quoting rules in `Completion` must be guarded by a countable domain.

2. `no_self_quoting_extensional_code`: No subset `D : Set Completion` closed under
   application and quotation can contain all pure SKJ behaviors together with
   extensional `code`, `qapp`, and `qquote` (with `quote TOP` proper).
   Thus extensional `code`, `qapp`, and `qquote` cannot all lie in the domain of `quote`.
-/

@[expose] public noncomputable section

namespace Hstar.Quoting

open Observation Observation.Behavior ClosedLambda
open Completion (embed app)

local notation "BOT" => embed (Bot.bot : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "I" => embed (Algebra.denote Term.identity)

/-! ## Theorem 1: No unguarded `quote` + `qapp` on `Completion` -/

private def numTerm : ℕ → Term
  | 0 => .s
  | n + 1 => .app .j (numTerm n)

private theorem numTerm_injective : Function.Injective numTerm := by
  intro n m h
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => cases h
  | succ n ih =>
    cases m with
    | zero => cases h
    | succ m => exact congrArg Nat.succ (ih (Term.app.inj h).2)

private def tagTerm (n : ℕ) (b : Bool) : Term :=
  if b then .app .k (numTerm n) else .app .s (numTerm n)

private theorem tagTerm_injective {n m : ℕ} {a b : Bool} (h : tagTerm n a = tagTerm m b) :
    n = m ∧ a = b := by
  cases a <;> cases b <;> simp only [tagTerm, Bool.false_eq_true, ↓reduceIte] at h
  · exact ⟨numTerm_injective (Term.app.inj h).2, rfl⟩
  · cases (Term.app.inj h).1
  · cases (Term.app.inj h).1
  · exact ⟨numTerm_injective (Term.app.inj h).2, rfl⟩

private def graphSet (α : ℕ → Bool) : Set Term :=
  {t | ∃ n, t = tagTerm n (α n)}

private def memTest (t : Term) : Behavior :=
  lam1 (v0 ⋆ cst (Behavior.app PlotkinFlat.eqC (PlotkinFlat.quote t)))

private theorem memTest_apply (t : Term) (y : Behavior) :
    Behavior.app (memTest t) y = Behavior.app y (Behavior.app PlotkinFlat.eqC (PlotkinFlat.quote t)) := by
  unfold memTest
  beta

private theorem app_memTest_pack (t : Term) (s : Set Term) :
    app (embed (memTest t)) (Semiset.pack s) =
      open Classical in embed (if t ∈ s then Plotkin.idB else ⊥) := by
  classical
  have h1 : app (embed (memTest t)) (Semiset.pack s) =
      app (Semiset.pack s) (embed (Behavior.app PlotkinFlat.eqC (PlotkinFlat.quote t))) := by
    apply le_antisymm
    · refine iSup_le fun f => iSup_le fun y => ?_
      have hf := (Completion.embed_le_iff _ _).mp f.property
      have hle : Behavior.app f.val y.val ≤ Behavior.app y.val (Behavior.app PlotkinFlat.eqC (PlotkinFlat.quote t)) :=
        (Behavior.app_mono hf le_rfl).trans (memTest_apply t y.val).le
      exact ((Completion.embed_le_iff _ _).mpr hle).trans (Completion.embed_app_le y.property le_rfl)
    · refine iSup_le fun y => iSup_le fun g => ?_
      have hg := (Completion.embed_le_iff _ _).mp g.property
      have hle : Behavior.app y.val g.val ≤ Behavior.app (memTest t) y.val :=
        (Behavior.app_mono le_rfl hg).trans (memTest_apply t y.val).ge
      exact ((Completion.embed_le_iff _ _).mpr hle).trans (Completion.embed_app_le le_rfl y.property)
  rw [h1, Semiset.contains]

private theorem sup_memTest_app (F : Finset Term) (s : Set Term) :
    app (embed (F.sup memTest)) (Semiset.pack s) =
      ⨆ t ∈ F, open Classical in embed (if t ∈ s then Plotkin.idB else ⊥) := by
  classical
  induction F using Finset.induction with
  | empty =>
    simp only [Finset.sup_empty, Finset.notMem_empty, iSup_false, iSup_bot]
    apply le_antisymm _ bot_le
    refine iSup_le fun f => iSup_le fun y => ?_
    have hf : f.val ≤ ⊥ := (Completion.embed_le_iff _ _).mp f.property
    have hle : Behavior.app f.val y.val ≤ ⊥ := (Behavior.app_mono hf le_rfl).trans (Behavior.bot_apply _).le
    exact ((Completion.embed_le_iff _ _).mpr hle).trans (Completion.embed_bot_le _)
  | @insert t F ht ih =>
    rw [Finset.sup_insert, Completion.embed_sup, Completion.sup_app, app_memTest_pack, ih]
    apply le_antisymm
    · refine sup_le (le_iSup_of_le t (le_iSup_of_le (Finset.mem_insert_self t F) le_rfl))
        (iSup_le fun u => iSup_le fun hu => le_iSup_of_le u (le_iSup_of_le (Finset.mem_insert_of_mem hu) le_rfl))
    · refine iSup_le fun u => iSup_le fun hu => ?_
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact le_sup_left
      · have hle : embed (if u ∈ s then Plotkin.idB else ⊥) ≤
            ⨆ v ∈ F, embed (if v ∈ s then Plotkin.idB else ⊥) :=
          le_iSup_of_le u (le_iSup_of_le hu' le_rfl)
        exact hle.trans le_sup_right

private def compTester (α : ℕ → Bool) : Completion :=
  ⨆ F : {F : Finset Term // (F : Set Term) ⊆ (graphSet α)ᶜ}, embed (F.val.sup memTest)

private theorem directed_compTester (α : ℕ → Bool) :
    Directed (· ≤ ·) (fun F : {F : Finset Term // (F : Set Term) ⊆ (graphSet α)ᶜ} => F.val.sup memTest) := by
  classical
  rintro ⟨F1, h1⟩ ⟨F2, h2⟩
  refine ⟨⟨F1 ∪ F2, by rw [Finset.coe_union]; exact Set.union_subset h1 h2⟩, ?_, ?_⟩
  · exact Finset.sup_mono Finset.subset_union_left
  · exact Finset.sup_mono Finset.subset_union_right

private theorem app_compTester_self (α : ℕ → Bool) :
    app (compTester α) (Semiset.pack (graphSet α)) = BOT := by
  classical
  have hne : Nonempty {F : Finset Term // (F : Set Term) ⊆ (graphSet α)ᶜ} := ⟨⟨∅, by simp⟩⟩
  rw [compTester]
  conv_lhs => rw [← Completion.iSup_embed_below (Semiset.pack (graphSet α))]
  rw [Completion.app_iSup_embed _ _ (directed_compTester α) (Completion.below_directed _)]
  apply le_antisymm _ (Completion.embed_bot_le _)
  refine iSup_le fun F => iSup_le fun y => ?_
  have hle : embed (Behavior.app (F.val.sup memTest) y.val) ≤ app (embed (F.val.sup memTest)) (Semiset.pack (graphSet α)) :=
    Completion.embed_app_le le_rfl y.property
  rw [sup_memTest_app] at hle
  refine hle.trans (iSup_le fun t => iSup_le fun ht => ?_)
  have hnot : t ∉ graphSet α := F.property ht
  rw [ite_eq_right hnot]

private theorem app_compTester_ne {α β : ℕ → Bool} (hne : α ≠ β) :
    app (compTester α) (Semiset.pack (graphSet β)) = I := by
  classical
  have hne_idx : Nonempty {F : Finset Term // (F : Set Term) ⊆ (graphSet α)ᶜ} := ⟨⟨∅, by simp⟩⟩
  have hex : ∃ n, α n ≠ β n := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨n, hn⟩ := hex
  apply le_antisymm
  · rw [compTester]
    conv_lhs => rw [← Completion.iSup_embed_below (Semiset.pack (graphSet β))]
    rw [Completion.app_iSup_embed _ _ (directed_compTester α) (Completion.below_directed _)]
    refine iSup_le fun F => iSup_le fun y => ?_
    have hle : embed (Behavior.app (F.val.sup memTest) y.val) ≤ app (embed (F.val.sup memTest)) (Semiset.pack (graphSet β)) :=
      Completion.embed_app_le le_rfl y.property
    rw [sup_memTest_app] at hle
    refine hle.trans (iSup_le fun t => iSup_le fun _ => ?_)
    split_ifs
    · exact le_rfl
    · exact Completion.embed_bot_le _
  · let t := tagTerm n (β n)
    have ht_not_a : t ∉ graphSet α := by
      rintro ⟨m, hm⟩
      obtain ⟨rfl, hab⟩ := tagTerm_injective hm
      exact hn hab.symm
    let F : {F : Finset Term // (F : Set Term) ⊆ (graphSet α)ᶜ} :=
      ⟨{t}, by intro u hu; rw [Finset.mem_coe, Finset.mem_singleton] at hu; exact hu ▸ ht_not_a⟩
    have hle : embed (memTest t) ≤ compTester α := by
      have h := le_iSup (fun G : {F : Finset Term // (F : Set Term) ⊆ (graphSet α)ᶜ} => embed (G.val.sup memTest)) F
      simp only [F, Finset.sup_singleton] at h
      exact h
    have happ : app (embed (memTest t)) (Semiset.pack (graphSet β)) ≤
        app (compTester α) (Semiset.pack (graphSet β)) :=
      iSup_le fun f => iSup_le fun y => Completion.embed_app_le (f.property.trans hle) y.property
    rw [app_memTest_pack, ite_eq_left ⟨n, rfl⟩] at happ
    exact happ

private theorem exists_triple_of_mem_app_app {qapp qf qx : Completion} {args : List Code}
    (h : args ∈ (app (app qapp qf) qx).carrier) :
    ∃ q : Completion.Below qapp, ∃ f : Completion.Below qf, ∃ u : Completion.Below qx,
      args ∈ (Behavior.app (Behavior.app q.val f.val) u.val).traces := by
  obtain ⟨h1, hh1⟩ := (Completion.mem_iSup _ _).mp h
  obtain ⟨u, hu⟩ := (Completion.mem_iSup _ _).mp hh1
  have hout : Behavior.ofCode u.val.out = u.val := Quotient.out_eq _
  rw [Completion.mem_embed, ← hout, Behavior.mem_traces_app] at hu
  have h1mem : u.val.out :: args ∈ (app qapp qf).carrier := h1.property hu
  obtain ⟨q, hq⟩ := (Completion.mem_iSup _ _).mp h1mem
  obtain ⟨f, hf⟩ := (Completion.mem_iSup _ _).mp hq
  rw [Completion.mem_embed, ← Behavior.mem_traces_app, hout] at hf
  exact ⟨q, f, u, hf⟩

private theorem not_injective_to_nat (f : (ℕ → Bool) → ℕ) : ¬ Function.Injective f := by
  classical
  intro hinj
  let diag : ℕ → Bool := fun n => if h : ∃ α, f α = n then !(h.choose n) else false
  let n := f diag
  have hex : ∃ α, f α = n := ⟨diag, rfl⟩
  have hchoose : hex.choose = diag := hinj hex.choose_spec
  have hval : diag n = !(diag n) := by
    change (if h : ∃ α, f α = n then !(h.choose n) else false) = !(diag n)
    rw [dite_eq_left hex, hchoose]
  cases diag n <;> simp at hval

private def encodeTerm : Term → ℕ
  | .s => 0
  | .k => 1
  | .j => 2
  | .app f x => Nat.pair (encodeTerm f) (encodeTerm x) + 3

private theorem encodeTerm_injective : Function.Injective encodeTerm := by
  intro a b h
  induction a generalizing b with
  | s => cases b <;> simp [encodeTerm] at h ⊢
  | k => cases b <;> simp [encodeTerm] at h ⊢
  | j => cases b <;> simp [encodeTerm] at h ⊢
  | app f x ihf ihx =>
    cases b with
    | app g y =>
      simp only [encodeTerm, Nat.add_right_cancel_iff] at h
      have hu := congrArg Nat.unpair h
      simp only [Nat.unpair_pair, Prod.mk.injEq] at hu
      rw [ihf hu.1, ihx hu.2]
    | _ => simp [encodeTerm] at h

private def encodeTriple (t : Term × Term × Term) : ℕ :=
  encodeTerm (.app t.1 (.app t.2.1 t.2.2))

private theorem encodeTriple_injective : Function.Injective encodeTriple := by
  rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
  have h1 := encodeTerm_injective h
  obtain ⟨rfl, h2⟩ := Term.app.inj h1
  obtain ⟨rfl, rfl⟩ := Term.app.inj h2
  rfl

/-- No flat `quote : Completion → Completion` admits a continuous `qapp : Completion`
satisfying `qapp (quote f) (quote x) = quote (f x)` for all `f, x : Completion`. -/
theorem no_completed_qapp (quote : Completion → Completion) (qapp : Completion)
    (hflat : ¬ quote BOT ≤ quote I)
    (hqapp : ∀ f x : Completion, app (app qapp (quote f)) (quote x) = quote (app f x)) : False := by
  classical
  have hdiff : ∃ args, args ∈ (quote BOT).carrier ∧ args ∉ (quote I).carrier := by
    by_contra h
    push Not at h
    exact hflat h
  obtain ⟨args, hbot, hnotI⟩ := hdiff
  have hex : ∀ α : ℕ → Bool,
      ∃ t : Term × Term × Term,
        embed (Algebra.denote t.1) ≤ qapp ∧
        embed (Algebra.denote t.2.1) ≤ quote (compTester α) ∧
        embed (Algebra.denote t.2.2) ≤ quote (Semiset.pack (graphSet α)) ∧
        args ∈ (Behavior.app (Behavior.app (Algebra.denote t.1) (Algebra.denote t.2.1))
          (Algebra.denote t.2.2)).traces := by
    intro α
    have hmem : args ∈ (app (app qapp (quote (compTester α)))
        (quote (Semiset.pack (graphSet α)))).carrier := by
      rw [hqapp, app_compTester_self]
      exact hbot
    obtain ⟨q, f, u, htr⟩ := exists_triple_of_mem_app_app hmem
    refine ⟨(termOf q.val, termOf f.val, termOf u.val), ?_, ?_, ?_, ?_⟩
    · rw [denote_termOf]; exact q.property
    · rw [denote_termOf]; exact f.property
    · rw [denote_termOf]; exact u.property
    · simpa only [denote_termOf] using htr
  have hnotinj := not_injective_to_nat (fun α : ℕ → Bool => encodeTriple (hex α).choose)
  have hpair : ∃ α β : ℕ → Bool, α ≠ β ∧ (hex α).choose = (hex β).choose := by
    by_contra h
    push Not at h
    exact hnotinj fun α β hab => by_contra fun hne => h α β hne (encodeTriple_injective hab)
  obtain ⟨α, β, hne, heq⟩ := hpair
  obtain ⟨hq, hf, _, htr⟩ := (hex α).choose_spec
  obtain ⟨_, _, hu, _⟩ := (hex β).choose_spec
  rw [← heq] at hu
  have hle : embed (Behavior.app (Behavior.app (Algebra.denote (hex α).choose.1)
      (Algebra.denote (hex α).choose.2.1)) (Algebra.denote (hex α).choose.2.2)) ≤ quote I := by
    calc _ ≤ app (app qapp (quote (compTester α))) (quote (Semiset.pack (graphSet β))) :=
          Completion.embed_app_le (Completion.embed_app_le hq hf) hu
      _ = quote (app (compTester α) (Semiset.pack (graphSet β))) := hqapp _ _
      _ = quote I := by rw [app_compTester_ne hne]
  exact hnotI (hle htr)

/-! ## Theorem 2: No self-quoting extensional `code` + `qapp` + `qquote` -/

private def applyArgsBehavior : List Code → Behavior
  | [] => Algebra.denote .identity
  | c :: cs =>
    lam1 (cst (applyArgsBehavior cs) ⋆ (v0 ⋆ cst (Behavior.ofCode c)))

private theorem applyArgsBehavior_apply (args : List Code) (b : Behavior) :
    Behavior.app (applyArgsBehavior args) b =
      args.foldl (fun acc c => Behavior.app acc (Behavior.ofCode c)) b := by
  induction args generalizing b with
  | nil => exact Behavior.identity_apply b
  | cons c cs ih =>
    have h1 : Behavior.app (applyArgsBehavior (c :: cs)) b =
        Behavior.app (applyArgsBehavior cs) (Behavior.app b (Behavior.ofCode c)) := by
      change Behavior.app (lam1 (cst (applyArgsBehavior cs) ⋆ (v0 ⋆ cst (Behavior.ofCode c)))) b = _
      beta
    rw [h1, ih, List.foldl_cons]

private theorem mem_traces_foldl (args : List Code) (b : Behavior) :
    [] ∈ (args.foldl (fun acc c => Behavior.app acc (Behavior.ofCode c)) b).traces ↔
      args ∈ b.traces := by
  induction args generalizing b with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, ih, Behavior.mem_traces_app]

private theorem foldl_top (args : List Code) :
    args.foldl (fun acc c => Behavior.app acc (Behavior.ofCode c)) (Top.top : Behavior) = Top.top := by
  induction args with
  | nil => rfl
  | cons c cs ih => rw [List.foldl_cons, Behavior.top_apply, ih]

private theorem completion_b_apply (f g x : Completion) :
    app (app (app (embed (Algebra.denote .b)) f) g) x = app f (app g x) := by
  simpa only [Completion.comp] using Completion.comp_apply f g x

private theorem iSup_prod_eq {ι κ : Type*} (f : ι → κ → Completion) :
    (⨆ i, ⨆ j, f i j) = ⨆ p : ι × κ, f p.1 p.2 :=
  le_antisymm
    (iSup_le fun i => iSup_le fun j => le_iSup (fun p : ι × κ => f p.1 p.2) (i, j))
    (iSup_le fun p => le_iSup_of_le p.1 (le_iSup_of_le p.2 le_rfl))

private theorem completion_s_apply (f g x : Completion) :
    app (app (app (embed (Algebra.denote .s)) f) g) x = app (app f x) (app g x) := by
  have h1 : ∀ a b c : Behavior,
      Behavior.app (Behavior.app (Behavior.app (Algebra.denote .s) a) b) c =
        Behavior.app (Behavior.app a c) (Behavior.app b c) :=
    fun a b c => Algebra.s_apply (D := Behavior) a b c
  have hdu : Directed (· ≤ ·) (fun a : Completion.Below f => Behavior.app (Algebra.denote .s) a.val) :=
    Directed.mono_comp (· ≤ ·) (fun _ _ h => Behavior.app_mono le_rfl h) (Completion.below_directed f)
  have hconstS : Directed (· ≤ ·) (fun _ : Unit => (Algebra.denote .s : Behavior)) := fun _ _ => ⟨(), le_rfl, le_rfl⟩
  have hSf : app (embed (Algebra.denote .s)) f = ⨆ a : Completion.Below f, embed (Behavior.app (Algebra.denote .s) a.val) := by
    conv_lhs => rw [← Completion.iSup_embed_below f]
    simpa only [iSup_const] using Completion.app_iSup_embed (fun _ : Unit => (Algebra.denote .s : Behavior))
      (fun a : Completion.Below f => a.val) hconstS (Completion.below_directed f)
  apply le_antisymm
  · rw [hSf]
    conv_lhs => rw [← Completion.iSup_embed_below g, ← Completion.iSup_embed_below x]
    rw [Completion.app_iSup_embed _ _ hdu (Completion.below_directed g), iSup_prod_eq]
    have hdir_fg : Directed (· ≤ ·) (fun p : Completion.Below f × Completion.Below g =>
        Behavior.app (Behavior.app (Algebra.denote .s) p.1.val) p.2.val) := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩
      obtain ⟨a, ha1, ha2⟩ := Completion.below_directed f a1 a2
      obtain ⟨b, hb1, hb2⟩ := Completion.below_directed g b1 b2
      exact ⟨⟨a, b⟩, Behavior.app_mono (Behavior.app_mono le_rfl ha1) hb1,
        Behavior.app_mono (Behavior.app_mono le_rfl ha2) hb2⟩
    rw [Completion.app_iSup_embed _ _ hdir_fg (Completion.below_directed x)]
    refine iSup_le fun ⟨a, b⟩ => iSup_le fun c => ?_
    rw [h1]
    exact Completion.embed_app_le (Completion.embed_app_le a.property c.property)
      (Completion.embed_app_le b.property c.property)
  · refine iSup_le fun fx => iSup_le fun gx => ?_
    have hfx : embed fx.val ≤ app f x := fx.property
    have hgx : embed gx.val ≤ app g x := gx.property
    intro args hargs
    have hmem : args ∈ (app (app f x) (app g x)).carrier := Completion.embed_app_le hfx hgx hargs
    have hdir_fx : Directed (· ≤ ·) (fun p : Completion.Below f × Completion.Below x => Behavior.app p.1.val p.2.val) := by
      rintro ⟨a1, c1⟩ ⟨a2, c2⟩
      obtain ⟨a, ha1, ha2⟩ := Completion.below_directed f a1 a2
      obtain ⟨c, hc1, hc2⟩ := Completion.below_directed x c1 c2
      exact ⟨⟨a, c⟩, Behavior.app_mono ha1 hc1, Behavior.app_mono ha2 hc2⟩
    have hdir_gx : Directed (· ≤ ·) (fun p : Completion.Below g × Completion.Below x => Behavior.app p.1.val p.2.val) := by
      rintro ⟨b1, c1⟩ ⟨b2, c2⟩
      obtain ⟨b, hb1, hb2⟩ := Completion.below_directed g b1 b2
      obtain ⟨c, hc1, hc2⟩ := Completion.below_directed x c1 c2
      exact ⟨⟨b, c⟩, Behavior.app_mono hb1 hc1, Behavior.app_mono hb2 hc2⟩
    have hfx_eq : app f x = ⨆ p : Completion.Below f × Completion.Below x, embed (Behavior.app p.1.val p.2.val) := by
      conv_lhs => rw [← Completion.iSup_embed_below f, ← Completion.iSup_embed_below x]
      rw [Completion.app_iSup_embed _ _ (Completion.below_directed f) (Completion.below_directed x), iSup_prod_eq]
    have hgx_eq : app g x = ⨆ p : Completion.Below g × Completion.Below x, embed (Behavior.app p.1.val p.2.val) := by
      conv_lhs => rw [← Completion.iSup_embed_below g, ← Completion.iSup_embed_below x]
      rw [Completion.app_iSup_embed _ _ (Completion.below_directed g) (Completion.below_directed x), iSup_prod_eq]
    have htot : app (app f x) (app g x) =
        ⨆ p : Completion.Below f × Completion.Below x, ⨆ q : Completion.Below g × Completion.Below x,
          embed (Behavior.app (Behavior.app p.1.val p.2.val) (Behavior.app q.1.val q.2.val)) := by
      rw [hfx_eq, hgx_eq, Completion.app_iSup_embed _ _ hdir_fx hdir_gx]
    rw [htot] at hmem
    obtain ⟨⟨a, c1⟩, h1m⟩ := (Completion.mem_iSup _ _).mp hmem
    obtain ⟨⟨b, c2⟩, h2m⟩ := (Completion.mem_iSup _ _).mp h1m
    obtain ⟨c, hc1, hc2⟩ := Completion.below_directed x c1 c2
    have hle : Behavior.app (Behavior.app a.val c1.val) (Behavior.app b.val c2.val) ≤
        Behavior.app (Behavior.app (Behavior.app (Algebra.denote .s) a.val) b.val) c.val := by
      rw [h1]
      exact Behavior.app_mono (Behavior.app_mono le_rfl hc1) (Behavior.app_mono le_rfl hc2)
    have hle_c : embed (Behavior.app (Behavior.app (Behavior.app (Algebra.denote .s) a.val) b.val) c.val) ≤
        app (app (app (embed (Algebra.denote .s)) f) g) x :=
      Completion.embed_app_le (Completion.embed_app_le (Completion.embed_app_le le_rfl a.property) b.property) c.property
    exact hle_c (((Completion.embed_le_iff _ _).mpr hle) h2m)

/-- No domain `D : Set Completion` containing all pure SKJ behaviors and closed under
application and quotation can contain extensional `code`, `qapp`, and `qquote`
together (with `quote TOP` proper). -/
theorem no_self_quoting_extensional_code
    (D : Set Completion) (quote : Completion → Completion) (code qapp qquote : Completion)
    (hD_embed : ∀ b : Behavior, embed b ∈ D)
    (hD_app : ∀ {x y}, x ∈ D → y ∈ D → app x y ∈ D)
    (hD_quote : ∀ {x}, x ∈ D → quote x ∈ D)
    (hD_code : code ∈ D) (hD_qapp : qapp ∈ D) (hD_qquote : qquote ∈ D)
    (hcode_fix : ∀ {x}, x ∈ D → app code (quote x) = quote x)
    (hcode_clash : ∀ {x y}, x ∈ D → y ∈ D → x ≠ y → app code (quote x ⊔ quote y) = TOP)
    (hqapp : ∀ {f x}, f ∈ D → x ∈ D → app (app qapp (quote f)) (quote x) = quote (app f x))
    (hqquote : ∀ {x}, x ∈ D → app qquote (quote x) = quote (quote x))
    (hproper_top : ¬ TOP ≤ quote TOP) : False := by
  have hdiff : ∃ args, args ∈ (TOP).carrier ∧ args ∉ (quote TOP).carrier := by
    by_contra h
    push Not at h
    exact hproper_top h
  obtain ⟨args, htop_args, hnot⟩ := hdiff
  let P : Behavior := applyArgsBehavior args
  have hP_top : app (embed P) TOP = TOP := by
    rw [Completion.app_embed, applyArgsBehavior_apply, foldl_top]
  have hP_quote_ne : app (embed P) (quote TOP) ≠ TOP := by
    intro heq
    have hnil : [] ∈ (app (embed P) (quote TOP)).carrier := by
      rw [heq]
      change [] ∈ (Top.top : Behavior).traces
      rw [← foldl_top args, mem_traces_foldl]
      exact htop_args
    obtain ⟨p, hp⟩ := (Completion.mem_iSup _ _).mp hnil
    obtain ⟨q, hq⟩ := (Completion.mem_iSup _ _).mp hp
    have hp_le : p.val ≤ P := (Completion.embed_le_iff _ _).mp p.property
    have htr : [] ∈ (Behavior.app P q.val).traces :=
      (Behavior.traces_le_iff _ _).mpr (Behavior.app_mono hp_le le_rfl) hq
    rw [applyArgsBehavior_apply, mem_traces_foldl] at htr
    exact hnot (q.property htr)
  let F : Completion :=
    app (app (embed (Algebra.denote .b)) (embed P))
      (app (app (embed (Algebra.denote .b)) code)
        (app (embed (Algebra.denote .j)) (quote TOP)))
  have hD_F : F ∈ D :=
    hD_app (hD_app (hD_embed _) (hD_embed _))
      (hD_app (hD_app (hD_embed _) hD_code)
        (hD_app (hD_embed _) (hD_quote (hD_embed _))))
  have hF_apply (c : Completion) : app F c = app (embed P) (app code (quote TOP ⊔ c)) := by
    simp only [F, completion_b_apply, Completion.j_apply]
  let w : Completion :=
    app (app (embed (Algebra.denote .b)) F)
      (app (app (embed (Algebra.denote .s)) qapp) qquote)
  have hD_w : w ∈ D :=
    hD_app (hD_app (hD_embed _) hD_F) (hD_app (hD_app (hD_embed _) hD_qapp) hD_qquote)
  let M : Completion := app w (quote w)
  have hD_M : M ∈ D := hD_app hD_w (hD_quote hD_w)
  have hM_fix : M = app F (quote M) := by
    calc M = app w (quote w) := rfl
      _ = app F (app (app qapp (quote w)) (app qquote (quote w))) := by
          simp only [w, completion_b_apply, completion_s_apply]
      _ = app F (app (app qapp (quote w)) (quote (quote w))) := by
          rw [hqquote hD_w]
      _ = app F (quote (app w (quote w))) := by
          rw [hqapp hD_w (hD_quote hD_w)]
      _ = app F (quote M) := rfl
  by_cases htop : M = TOP
  · have h1 := hM_fix
    rw [hF_apply, htop, sup_idem, hcode_fix (hD_embed _)] at h1
    exact hP_quote_ne h1.symm
  · have h1 := hM_fix
    rw [hF_apply, hcode_clash (hD_embed _) hD_M (Ne.symm htop), hP_top] at h1
    exact htop h1

end Hstar.Quoting
