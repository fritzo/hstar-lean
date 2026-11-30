module

public import Hstar.GenericABind.Scoped
import Hstar.GenericABind.HeadLaws

/-! A rigid forwarding target can be tested with the section of BOT from
a fresh pair. Other live retractions cannot recognize that section. -/

@[expose] public section

namespace Hstar.GenericABind

namespace Expr

/-- The pair name is reserved for the fresh forwarding test. -/
def avoidsPair {n : Nat} (name : Nat) : Expr n → Prop
  | .var _ | .code _ | .atom (.rigid _) => True
  | .atom (.sec a) | .atom (.retract a) => a ≠ name
  | .app f x | .join f x => f.avoidsPair name ∧ x.avoidsPair name
  | .lam b | .bind b => b.avoidsPair name

def testSection {n : Nat} (name : Nat) : Expr n := .app (.atom (.sec name)) (.code .bot)

def injectRigid {n : Nat} (name : Nat) : Expr n → Expr n
  | .atom (.rigid a) => if a = name then testSection name else .atom (.rigid a)
  | .app f x => .app (f.injectRigid name) (x.injectRigid name)
  | .join f x => .join (f.injectRigid name) (x.injectRigid name)
  | .lam b => .lam (b.injectRigid name)
  | .bind b => .bind (b.injectRigid name)
  | .code c => .code c
  | .var i => .var i
  | .atom (.sec a) => .atom (.sec a)
  | .atom (.retract a) => .atom (.retract a)

theorem avoidsPair_rename {n m : Nat} {a : Nat} {t : Expr n} (ht : t.avoidsPair a)
    (ρ : Fin n → Fin m) : (t.rename ρ).avoidsPair a := by
  induction t generalizing m with
  | var | code => exact ht
  | atom name => cases name <;> exact ht
  | app _ _ hf hx | join _ _ hf hx => exact ⟨hf ht.1 _, hx ht.2 _⟩
  | lam _ hb | bind _ hb => exact hb ht _

private theorem avoidsPair_lift {n m a : Nat} {σ : Fin n → Expr m}
    (hσ : ∀ i, (σ i).avoidsPair a) (i : Fin (n + 1)) :
    (liftSub σ i).avoidsPair a := by
  refine Fin.cases trivial (fun j => (avoidsPair_rename (hσ j) Fin.succ)) i

theorem avoidsPair_subst {n m a : Nat} {t : Expr n} (ht : t.avoidsPair a)
    (σ : Fin n → Expr m) (hσ : ∀ i, (σ i).avoidsPair a) :
    (t.subst σ).avoidsPair a := by
  induction t generalizing m with
  | var i => exact hσ i
  | code => exact ht
  | atom name => cases name <;> exact ht
  | app _ _ hf hx | join _ _ hf hx => exact ⟨hf ht.1 _ hσ, hx ht.2 _ hσ⟩
  | lam _ hb => exact hb ht _ (avoidsPair_lift hσ)
  | bind _ hb => exact hb ht _ (avoidsPair_lift (avoidsPair_lift hσ))

theorem avoidsPair_round {n a : Nat} {t : Expr n} (ht : t.avoidsPair a) (ns : List Nat) :
    (t.round ns).avoidsPair a := by
  induction t with
  | var | code => exact ht
  | atom atom =>
    cases atom with
    | rigid _ => simp only [Expr.round]; split <;> trivial
    | sec | retract => exact ht
  | app _ _ hf hx | join _ _ hf hx => exact ⟨hf ht.1, hx ht.2⟩
  | lam _ hb | bind _ hb => exact hb ht

theorem injectRigid_rename {n m : Nat} (t : Expr n) (a : Nat) (ρ : Fin n → Fin m) :
    (t.rename ρ).injectRigid a = (t.injectRigid a).rename ρ := by
  induction t generalizing m with
  | var | code => rfl
  | atom atom =>
    cases atom with
    | rigid b => by_cases h : b = a <;> simp [rename, injectRigid, testSection, h]
    | sec | retract => rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [rename, injectRigid, hf, hx]
  | lam _ hb | bind _ hb => simp only [rename, injectRigid, hb]

private theorem injectRigid_lift {n m : Nat} (σ : Fin n → Expr m) (a : Nat) (i : Fin (n + 1)) :
    (liftSub σ i).injectRigid a = liftSub (fun j => (σ j).injectRigid a) i := by
  refine Fin.cases rfl (fun j => ?_) i
  exact injectRigid_rename _ _ _

theorem injectRigid_subst {n m : Nat} (t : Expr n) (a : Nat) (σ : Fin n → Expr m) :
    (t.subst σ).injectRigid a = (t.injectRigid a).subst (fun i => (σ i).injectRigid a) := by
  induction t generalizing m with
  | var | code => rfl
  | atom atom =>
    cases atom with
    | rigid b => by_cases h : b = a <;> simp [subst, injectRigid, testSection, h]
    | sec | retract => rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [subst, injectRigid, hf, hx]
  | lam _ hb =>
    simp only [subst, injectRigid, hb]
    congr 2
    exact funext (injectRigid_lift σ a)
  | bind _ hb =>
    simp only [subst, injectRigid, hb]
    congr 2
    funext i
    rw [injectRigid_lift]
    congr 1
    exact funext (injectRigid_lift σ a)

theorem injectRigid_beta (b : Expr 1) (x : Expr 0) (a : Nat) :
    (b.beta x).injectRigid a = (b.injectRigid a).beta (x.injectRigid a) :=
  injectRigid_subst _ _ _

theorem injectRigid_openPair (b : Expr 2) (name a : Nat) :
    (b.openPair name).injectRigid a = (b.injectRigid a).openPair name := by
  rw [openPair, openPair, injectRigid_subst]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem injectRigid_round {n : Nat} (t : Expr n) (a : Nat) (ns : List Nat) (ha : a ∉ ns) :
    (t.round ns).injectRigid a = (t.injectRigid a).round ns := by
  induction t with
  | var | code => rfl
  | atom atom =>
    cases atom with
    | rigid b =>
      by_cases h : b = a
      · subst b
        simp [Expr.round, injectRigid, testSection, ha]
      · by_cases hm : b ∈ ns <;> simp [Expr.round, injectRigid, h, hm]
    | sec | retract => rfl
  | app _ _ hf hx | join _ _ hf hx => simp only [Expr.round, injectRigid, hf, hx]
  | lam _ hb | bind _ hb => simp only [Expr.round, injectRigid, hb]

end Expr

def Head.injectRigid (h : Head) (a : Nat) : Head :=
  if h.atom = some (.rigid a) then
    ⟨h.binders, some (.sec a), .code .bot :: h.args.map (Expr.injectRigid a)⟩
  else ⟨h.binders, h.atom, h.args.map (Expr.injectRigid a)⟩

theorem Head.injectRigid_binders (h : Head) (a : Nat) : (h.injectRigid a).binders = h.binders := by
  simp only [Head.injectRigid]
  split <;> rfl

theorem Head.injectRigid_withBinder (h : Head) (a b : Nat) :
    (h.withBinder b).injectRigid a = (h.injectRigid a).withBinder b := by
  by_cases he : h.atom = some (.rigid a) <;> simp [Head.injectRigid, Head.withBinder, he]

theorem Head.injectRigid_matches {h : Head} {a b : Nat} (hne : b ≠ a) :
    (h.injectRigid a).matches b ↔ h.matches b := by
  by_cases he : h.atom = some (.rigid a)
  · simp [Head.injectRigid, Head.matches, he, Ne.symm hne]
  · simp [Head.injectRigid, Head.matches, he]

theorem Head.injectRigid_rigid {h : Head} {a b : Nat} (hne : b ≠ a) :
    ((h.injectRigid a).atom ≠ some (.rigid b) ∨
      (h.injectRigid a).args.length ≠ (h.injectRigid a).binders.length) ↔
      (h.atom ≠ some (.rigid b) ∨ h.args.length ≠ h.binders.length) := by
  by_cases he : h.atom = some (.rigid a)
  · simp [Head.injectRigid, he, Ne.symm hne]
  · simp [Head.injectRigid, he]

end Hstar.GenericABind

namespace Hstar.GenericABind

private def AvoidStack (a : Nat) (xs : List (Expr 0)) : Prop := ∀ t ∈ xs, t.avoidsPair a

private theorem avoidNil (a : Nat) : AvoidStack a [] := by simp [AvoidStack]

private theorem avoidCons {a : Nat} {x : Expr 0} {xs : List (Expr 0)} :
    AvoidStack a (x :: xs) ↔ x.avoidsPair a ∧ AvoidStack a xs := by
  simp [AvoidStack]

private theorem avoidAppend {a : Nat} {xs ys : List (Expr 0)} :
    AvoidStack a (xs ++ ys) ↔ AvoidStack a xs ∧ AvoidStack a ys := by
  constructor
  · intro h
    exact ⟨fun t ht => h t (List.mem_append_left _ ht), fun t ht => h t (List.mem_append_right _ ht)⟩
  · rintro ⟨hx, hy⟩ t ht
    rcases List.mem_append.mp ht with h | h
    · exact hx t h
    · exact hy t h

private theorem avoidBeta {a : Nat} {body : Expr 1} {x : Expr 0}
    (hb : body.avoidsPair a) (hx : x.avoidsPair a) : (body.beta x).avoidsPair a :=
  Expr.avoidsPair_subst hb _ (fun _ => hx)

private theorem avoidOpenPair {a next : Nat} {body : Expr 2}
    (hb : body.avoidsPair a) (hne : next ≠ a) : (body.openPair next).avoidsPair a := by
  apply Expr.avoidsPair_subst hb
  intro i
  exact Fin.cases hne (fun _ => hne) i

private theorem injectAtom (next a : Nat) (atom : Atom) (xs : List (Expr 0))
    (hb : ∀ i, atom = .retract i → xs = []) :
    Exposes next ((Expr.atom atom).injectRigid a) (xs.map (Expr.injectRigid a)) next
      ((⟨[], some atom, xs⟩ : Head).injectRigid a) := by
  cases atom with
  | rigid b =>
    by_cases he : b = a
    · subst b
      simp only [Expr.injectRigid, ite_true, Head.injectRigid, Expr.testSection]
      exact .app (.atom (by intro i hi; cases hi))
    · have hn : some (Atom.rigid b) ≠ some (.rigid a) := fun h => he (Atom.rigid.inj (Option.some.inj h))
      simpa only [Expr.injectRigid, he, ite_false, Head.injectRigid, hn] using
        (Exposes.atom (next := next) (a := .rigid b) (args := xs.map (Expr.injectRigid a))
          (by intro i hi; cases hi))
  | sec b =>
    simp only [Expr.injectRigid, Head.injectRigid, Option.some.injEq, reduceCtorEq, ite_false]
    exact .atom (by intro i hi; cases hi)
  | retract b =>
    simp only [Expr.injectRigid, Head.injectRigid, Option.some.injEq, reduceCtorEq, ite_false]
    exact .atom (fun i hi => by rw [hb i hi, List.map_nil])

private theorem headNoCapture {next last a : Nat} {h : Head} (hs : Head.Live next last h)
    (ha : a < next) : a ∉ h.binders := fun hm => Nat.not_le_of_gt ha (hs.fresh _ hm).1

private theorem injectHead_sec (a b : Nat) (z : List Nat) (args : List (Expr 0)) :
    (⟨z, some (.sec b), args⟩ : Head).injectRigid a =
      ⟨z, some (.sec b), args.map (Expr.injectRigid a)⟩ := by
  simp [Head.injectRigid]

private theorem injectHead_rigid {a b : Nat} {h : Head} (hne : b ≠ a)
    (he : h.atom = some (.rigid b)) :
    h.injectRigid a = ⟨h.binders, some (.rigid b), h.args.map (Expr.injectRigid a)⟩ := by
  simp [Head.injectRigid, he, hne]

private theorem injectHead_top (a : Nat) : Head.top.injectRigid a = .top := by
  simp [Head.injectRigid, Head.top]

private structure AvoidHead (a : Nat) (h : Head) : Prop where
  section_avoided : h.atom ≠ some (.sec a)
  args : AvoidStack a h.args

private theorem avoidTop (a : Nat) : AvoidHead a .top :=
  ⟨by simp [Head.top], avoidNil a⟩

private theorem inject_exposes {next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) (a : Nat) :
    a < next → LiveAt next t → LiveStack next xs → t.avoidsPair a → AvoidStack a xs →
    AvoidHead a h ∧
      Exposes next (t.injectRigid a) (xs.map (Expr.injectRigid a)) last (h.injectRigid a) := by
  refine Exposes.rec
    (motive_1 := fun next t xs last h _ =>
      a < next → LiveAt next t → LiveStack next xs → t.avoidsPair a → AvoidStack a xs →
      AvoidHead a h ∧ Exposes next (t.injectRigid a) (xs.map (Expr.injectRigid a)) last (h.injectRigid a))
    (motive_2 := fun next t name last _ =>
      a < next → LiveAt next t → t.avoidsPair a → name ≠ a → BadForward next (t.injectRigid a) name last)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  · intro _ _ _ _ _ _ _
    exact ⟨avoidTop _, by simpa only [Expr.injectRigid, injectHead_top] using Exposes.top⟩
  · intro next atom xs hb _ _ _ hp hx
    have hn : some atom ≠ some (.sec a) := by
      intro he
      obtain rfl := Option.some.inj he
      exact hp rfl
    exact ⟨⟨hn, hx⟩, injectAtom next a atom xs hb⟩
  · intro _ _ _ _ _ _ _ ih hn ht hx htp hxp
    cases ht with
    | app hf hx' =>
      obtain ⟨ha, he⟩ := ih hn hf (.cons hx' hx) htp.1 (avoidCons.mpr ⟨htp.2, hxp⟩)
      exact ⟨ha, .app he⟩
  · intro _ f x _ _ _ _ ih hn _ hx _ hxp
    obtain ⟨ha, he⟩ := ih hn (.code f) (.cons (.code x) hx) trivial (avoidCons.mpr ⟨trivial, hxp⟩)
    exact ⟨ha, .codeApp he⟩
  · intro _ _ _ _ _ _ _ _ ih hn _ hx _ hxp
    rw [avoidCons, avoidCons, avoidCons] at hxp
    obtain ⟨ha, he⟩ := ih hn
      (.app (.app hx.head hx.tail.tail.head) (.app hx.tail.head hx.tail.tail.head)) hx.tail.tail.tail
      ⟨⟨hxp.1, hxp.2.2.1⟩, ⟨hxp.2.1, hxp.2.2.1⟩⟩ hxp.2.2.2
    exact ⟨ha, .s he⟩
  · intro _ _ _ _ _ _ _ ih hn _ hx _ hxp
    rw [avoidCons, avoidCons] at hxp
    obtain ⟨ha, he⟩ := ih hn hx.head hx.tail.tail hxp.1 hxp.2.2
    exact ⟨ha, .k he⟩
  · intro _ _ _ _ _ _ ih hn _ hx _ hxp
    rw [avoidCons] at hxp
    obtain ⟨ha, he⟩ := ih hn hx.head hx.tail hxp.1 hxp.2
    exact ⟨ha, .i he⟩
  · intro _ _ _ _ _ _ _ _ ih hn _ hx _ hxp
    rw [avoidCons, avoidCons, avoidCons] at hxp
    obtain ⟨ha, he⟩ := ih hn
      (.app hx.head (.app hx.tail.head hx.tail.tail.head)) hx.tail.tail.tail
      ⟨hxp.1, hxp.2.1, hxp.2.2.1⟩ hxp.2.2.2
    exact ⟨ha, .b he⟩
  · intro _ _ _ _ _ _ _ ih hn _ hx _ hxp
    rw [avoidCons, avoidCons] at hxp
    obtain ⟨ha, he⟩ := ih hn (.app (.app hx.head hx.tail.head) hx.tail.head) hx.tail.tail
      ⟨⟨hxp.1, hxp.2.1⟩, hxp.2.1⟩ hxp.2.2
    exact ⟨ha, .w he⟩
  · intro _ _ _ _ _ _ _ ih hn _ hx _ hxp
    rw [avoidCons, avoidCons] at hxp
    obtain ⟨ha, he⟩ := ih hn hx.head hx.tail.tail hxp.1 hxp.2.2
    exact ⟨ha, .jLeft he⟩
  · intro _ _ _ _ _ _ _ ih hn _ hx _ hxp
    rw [avoidCons, avoidCons] at hxp
    obtain ⟨ha, he⟩ := ih hn hx.tail.head hx.tail.tail hxp.2.1 hxp.2.2
    exact ⟨ha, .jRight he⟩
  · intro _ _ _ _ _ _ _ ih hn ht hx hp hxp
    cases ht with
    | join hf _ =>
      obtain ⟨ha, he⟩ := ih hn hf hx hp.1 hxp
      exact ⟨ha, .joinLeft he⟩
  · intro _ _ _ _ _ _ _ ih hn ht hx hp hxp
    cases ht with
    | join _ hx' =>
      obtain ⟨ha, he⟩ := ih hn hx' hx hp.2 hxp
      exact ⟨ha, .joinRight he⟩
  · intro next c xs last h hshort _ ih hn _ hx _ hxp
    obtain ⟨ha, he⟩ := ih (Nat.lt_of_lt_of_le hn (Nat.le_succ _)) (.code c)
      ((hx.weaken (Nat.le_succ next)).append (.cons (.atom _ (Nat.lt_succ_self _)) (.nil _)))
      trivial (avoidAppend.mpr ⟨hxp, avoidCons.mpr ⟨trivial, avoidNil _⟩⟩)
    refine ⟨⟨ha.section_avoided, ha.args⟩, ?_⟩
    rw [Head.injectRigid_withBinder]
    apply Exposes.etaCode (by simpa using hshort)
    simpa only [List.map_append, List.map_cons, List.map_nil, Expr.injectRigid, Nat.ne_of_gt hn, ite_false] using he
  · intro _ _ _ _ _ _ _ ih hn ht hx hp hxp
    cases ht with
    | lam hb =>
      rw [avoidCons] at hxp
      obtain ⟨ha, he⟩ := ih hn (hb.beta hx.head) hx.tail (avoidBeta hp hxp.1) hxp.2
      rw [Expr.injectRigid_beta] at he
      exact ⟨ha, .beta he⟩
  · intro next _ _ _ _ ih hn ht _ hp _
    cases ht with
    | lam hb =>
      obtain ⟨ha, he⟩ := ih (Nat.lt_of_lt_of_le hn (Nat.le_succ _))
        ((hb.weaken (Nat.le_succ next)).beta (.atom _ (Nat.lt_succ_self _))) (.nil _)
        (avoidBeta hp trivial) (avoidNil _)
      simp only [Expr.injectRigid_beta, Expr.injectRigid, Nat.ne_of_gt hn, ite_false] at he
      exact ⟨⟨ha.section_avoided, ha.args⟩, Head.injectRigid_withBinder _ _ _ ▸ Exposes.lambda he⟩
  · intro next _ _ _ _ _ ih hn ht hx hp hxp
    cases ht with
    | bind hb =>
      obtain ⟨ha, he⟩ := ih (Nat.lt_of_lt_of_le hn (Nat.le_succ _)) hb.openPair
        (hx.weaken (Nat.le_succ next)) (avoidOpenPair hp (Nat.ne_of_gt hn)) hxp
      rw [Expr.injectRigid_openPair] at he
      exact ⟨ha, .bind he⟩
  · intro _ b _ _ _ _ _ hmis ih hn _ hx hr hxp
    rw [avoidCons] at hxp
    obtain ⟨_, he⟩ := ih hn hx.head (.nil _) hxp.1 (avoidNil _)
    refine ⟨avoidTop _, ?_⟩
    simpa only [Expr.injectRigid, List.map_cons, injectHead_top] using
      (Exposes.mismatch he (fun hm => hmis ((Head.injectRigid_matches hr).mp hm)))
  · intro _ b t _ mid _ z x fields _ hr hlen _ iht ihx hn _ hx _ hxp
    rw [avoidCons] at hxp
    have hs := hr.live hx.head (.nil _)
    obtain ⟨ha, he⟩ := iht hn hx.head (.nil _) hxp.1 (avoidNil _)
    have haf := avoidCons.mp ha.args
    obtain ⟨hb, hx'⟩ := ihx (Nat.lt_of_lt_of_le hn hs.advance) (hs.args.head.round _)
      (hx.tail.weaken hs.advance) (Expr.avoidsPair_round haf.1 _) hxp.2
    rw [injectHead_sec] at he
    rw [Expr.injectRigid_round x a z (headNoCapture hs hn)] at hx'
    refine ⟨hb, ?_⟩
    simpa only [Expr.injectRigid, List.map_cons] using
      (Exposes.payload he (by simpa only [List.length_map] using hlen) hx')
  · intro _ b t _ mid _ z x fields i arg name hr hlen harg hname _ iht ihbad hn _ hx _ hxp
    rw [avoidCons] at hxp
    have hs := hr.live hx.head (.nil _)
    obtain ⟨ha, he⟩ := iht hn hx.head (.nil _) hxp.1 (avoidNil _)
    have haf := avoidCons.mp ha.args
    have hnm := (hs.fresh name (List.mem_of_getElem? hname)).1
    have hav := haf.2 arg (List.mem_of_getElem? harg)
    have hbad := ihbad (Nat.lt_of_lt_of_le hn hs.advance)
      ((hs.args.tail arg (List.mem_of_getElem? harg)).round _) (Expr.avoidsPair_round hav _)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le hn hnm))
    rw [injectHead_sec] at he
    rw [Expr.injectRigid_round _ _ _ (fun hm => headNoCapture hs hn (List.mem_filter.mp hm).1)] at hbad
    have hi : (fields.map (Expr.injectRigid a))[i]? = some (arg.injectRigid a) := by
      simp [List.getElem?_map, harg]
    refine ⟨avoidTop _, ?_⟩
    simpa only [Expr.injectRigid, List.map_cons, injectHead_top] using
      (Exposes.forwarding he (by simpa only [List.length_map] using hlen) hi hname hbad)
  · intro _ _ name _ _ hr hne iht hn ht hp hname
    obtain ⟨_, he⟩ := iht hn ht (.nil _) hp (avoidNil _)
    exact .mismatch he ((Head.injectRigid_rigid hname).mpr hne)
  · intro _ _ name _ _ h i arg target hr hhead hlen harg htarget _ iht ihbad hn ht hp hname
    have hs := hr.live ht (.nil _)
    obtain ⟨ha, he⟩ := iht hn ht (.nil _) hp (avoidNil _)
    have hnm := (hs.fresh target (List.mem_of_getElem? htarget)).1
    have hav := ha.args arg (List.mem_of_getElem? harg)
    have hbad := ihbad (Nat.lt_of_lt_of_le hn hs.advance)
      ((hs.args arg (List.mem_of_getElem? harg)).round _) (Expr.avoidsPair_round hav _)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le hn hnm))
    rw [injectHead_rigid hname hhead] at he
    rw [Expr.injectRigid_round _ _ _ (fun hm => headNoCapture hs hn (List.mem_filter.mp hm).1)] at hbad
    have hi : (h.args.map (Expr.injectRigid a))[i]? = some (arg.injectRigid a) := by
      simp [List.getElem?_map, harg]
    exact .field he rfl (by simpa only [List.length_map] using hlen) hi htarget hbad

end Hstar.GenericABind

namespace Hstar.GenericABind

private theorem inject_bad {next last name : Nat} {t : Expr 0} (run : BadForward next t name last)
    (a : Nat) : a < next → LiveAt next t → t.avoidsPair a → name ≠ a →
      BadForward next (t.injectRigid a) name last := by
  refine BadForward.rec (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun next t name last _ =>
      a < next → LiveAt next t → t.avoidsPair a → name ≠ a →
        BadForward next (t.injectRigid a) name last)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  all_goals try solve | intros; exact True.intro
  · intro _ _ name _ _ hr hne _ hn ht hp hname
    obtain ⟨_, he⟩ := inject_exposes hr a hn ht (.nil _) hp (avoidNil _)
    exact .mismatch he ((Head.injectRigid_rigid hname).mpr hne)
  · intro _ _ name _ _ h i arg target hr hhead hlen harg htarget _ _ ihbad hn ht hp hname
    have hs := hr.live ht (.nil _)
    obtain ⟨ha, he⟩ := inject_exposes hr a hn ht (.nil _) hp (avoidNil _)
    have hnm := (hs.fresh target (List.mem_of_getElem? htarget)).1
    have hav := ha.args arg (List.mem_of_getElem? harg)
    have hbad := ihbad (Nat.lt_of_lt_of_le hn hs.advance)
      ((hs.args arg (List.mem_of_getElem? harg)).round _) (Expr.avoidsPair_round hav _)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le hn hnm))
    rw [injectHead_rigid hname hhead] at he
    rw [Expr.injectRigid_round _ _ _ (fun hm => headNoCapture hs hn (List.mem_filter.mp hm).1)] at hbad
    have hi : (h.args.map (Expr.injectRigid a))[i]? = some (arg.injectRigid a) := by
      simp [List.getElem?_map, harg]
    exact .field he rfl (by simpa only [List.length_map] using hlen) hi htarget hbad

private theorem inject_matches_target (h : Head) (a : Nat) (ha : AvoidHead a h) :
    (h.injectRigid a).matches a ↔
      h.atom = some (.rigid a) ∧ h.args.length = h.binders.length := by
  by_cases he : h.atom = some (.rigid a)
  · simp [Head.injectRigid, Head.matches, he]
  · simp [Head.injectRigid, Head.matches, he, ha.section_avoided]

/-- Every finite structural defect fires the nominal SEMI test with a fresh
pair. The numeric label of the rigid target is reserved for that pair,
and replacing the target puts the section of BOT in every occurrence. -/
theorem BadForward.fresh_section_test {next last a : Nat} {t : Expr 0}
    (run : BadForward next t a last) (ht : LiveAt next t) (ha : a < next)
    (hp : t.avoidsPair a) :
    Exposes next (.app (.atom (.retract a)) (t.injectRigid a)) [] last .top := by
  cases run with
  | mismatch exposure hne =>
    obtain ⟨hs, he⟩ := inject_exposes exposure a ha ht (.nil _) hp (avoidNil _)
    apply Exposes.app
    refine .mismatch he ?_
    intro hm
    have hsame := (inject_matches_target _ _ hs).mp hm
    exact hne.elim (fun h => h hsame.1) (fun h => h hsame.2)
  | @field _ _ _ mid _ head i arg name exposure hhead hlen harg hname hbad =>
    have hs := exposure.live ht (.nil _)
    obtain ⟨hav, he⟩ := inject_exposes exposure a ha ht (.nil _) hp (avoidNil _)
    have hargmem := List.mem_of_getElem? harg
    have hnew : name ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha (hs.fresh name (List.mem_of_getElem? hname)).1)
    have hbad' := inject_bad hbad a (Nat.lt_of_lt_of_le ha hs.advance)
      ((hs.args arg hargmem).round _) (Expr.avoidsPair_round (hav.args arg hargmem) _) hnew
    rw [Expr.injectRigid_round _ _ _ (fun hm => headNoCapture hs ha (List.mem_filter.mp hm).1)] at hbad'
    simp only [Head.injectRigid, hhead, ite_true] at he
    have hf : (head.args.map (Expr.injectRigid a))[i]? = some (arg.injectRigid a) := by
      simp [List.getElem?_map, harg]
    exact .app (.forwarding he (by simpa only [List.length_map] using hlen) hf hname hbad')

end Hstar.GenericABind

namespace Hstar.GenericABind

private inductive Injection (a : Nat) : {n : Nat} → Expr n → Expr n → Prop where
  | var {n : Nat} (i : Fin n) : Injection a (.var i) (.var i)
  | code {n : Nat} (c : Observation.Code) : Injection a (.code (n := n) c) (.code c)
  | atom {n : Nat} (x : Atom) : x ≠ .rigid a → Injection a (.atom (n := n) x) (.atom x)
  | target {n : Nat} : Injection a (.atom (n := n) (.rigid a)) (.testSection a)
  | app {n : Nat} {f g x y : Expr n} : Injection a f g → Injection a x y →
      Injection a (.app f x) (.app g y)
  | join {n : Nat} {f g x y : Expr n} : Injection a f g → Injection a x y →
      Injection a (.join f x) (.join g y)
  | lam {n : Nat} {x y : Expr (n + 1)} : Injection a x y → Injection a (.lam x) (.lam y)
  | bind {n : Nat} {x y : Expr (n + 2)} : Injection a x y → Injection a (.bind x) (.bind y)

private theorem Injection.eq {a n : Nat} {x y : Expr n} (h : Injection a x y) :
    x.injectRigid a = y := by
  induction h with
  | var | code => rfl
  | atom x h =>
    cases x with
    | rigid b =>
      have hn : b ≠ a := fun he => h (he ▸ rfl)
      simp [Expr.injectRigid, hn]
    | sec | retract => rfl
  | target => simp [Expr.injectRigid]
  | app _ _ hf hx | join _ _ hf hx => simp only [Expr.injectRigid, hf, hx]
  | lam _ h | bind _ h => simp only [Expr.injectRigid, h]

private theorem Injection.ofExpr {n : Nat} (a : Nat) (x : Expr n) : Injection a x (x.injectRigid a) := by
  induction x with
  | var i => exact .var i
  | code c => exact .code c
  | atom x =>
    cases x with
    | rigid b =>
      by_cases hb : b = a
      · subst b
        simpa [Expr.injectRigid] using (Injection.target (a := a))
      · simp only [Expr.injectRigid, hb, ite_false]
        exact .atom _ (fun he => hb (Atom.rigid.inj he))
    | sec | retract => exact .atom _ (by intro he; cases he)
  | app _ _ hf hx => exact .app hf hx
  | join _ _ hf hx => exact .join hf hx
  | lam _ h => exact .lam h
  | bind _ h => exact .bind h

private theorem Injection.ofEq {a n : Nat} {x y : Expr n} (h : x.injectRigid a = y) :
    Injection a x y := h ▸ Injection.ofExpr a x

private theorem injection_stack_eq {a : Nat} {xs ys : List (Expr 0)}
    (h : List.Forall₂ (Injection a) xs ys) : xs.map (Expr.injectRigid a) = ys := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h.eq, ih]

private theorem injection_stack_append {a : Nat} {xs ys : List (Expr 0)}
    (h : List.Forall₂ (Injection a) xs ys) {x y : Expr 0} (hxy : Injection a x y) :
    List.Forall₂ (Injection a) (xs ++ [x]) (ys ++ [y]) := by
  induction h with
  | nil => exact .cons hxy .nil
  | cons h _ ih => exact .cons h ih

private theorem inject_sec_inv {a b : Nat} {h : Head} (hne : b ≠ a)
    (he : (h.injectRigid a).atom = some (.sec b)) : h.atom = some (.sec b) := by
  by_cases hr : h.atom = some (.rigid a)
  · simp only [Head.injectRigid, hr, ite_true, Option.some.injEq, Atom.sec.injEq] at he
    exact (hne he.symm).elim
  · simpa only [Head.injectRigid, hr, ite_false] using he

private theorem inject_rigid_inv {a b : Nat} {h : Head}
    (he : (h.injectRigid a).atom = some (.rigid b)) : h.atom = some (.rigid b) ∧ b ≠ a := by
  by_cases hr : h.atom = some (.rigid a)
  · simp [Head.injectRigid, hr] at he
  · have hp : h.atom = some (.rigid b) := by simpa only [Head.injectRigid, hr, ite_false] using he
    exact ⟨hp, fun h => hr (h ▸ hp)⟩

private theorem inverse_exposes {next last : Nat} {t : Expr 0} {xs : List (Expr 0)} {h : Head}
    (run : Exposes next t xs last h) (a : Nat) :
    ∀ source args, Injection a source t → List.Forall₂ (Injection a) args xs →
      a < next → LiveAt next source → LiveStack next args → source.avoidsPair a → AvoidStack a args →
      ∃ h₀, Exposes next source args last h₀ ∧ h₀.injectRigid a = h := by
  refine Exposes.rec
    (motive_1 := fun next t xs last h _ =>
      ∀ source args, Injection a source t → List.Forall₂ (Injection a) args xs →
        a < next → LiveAt next source → LiveStack next args → source.avoidsPair a → AvoidStack a args →
        ∃ h₀, Exposes next source args last h₀ ∧ h₀.injectRigid a = h)
    (motive_2 := fun next t name last _ =>
      ∀ source, Injection a source t → a < next → LiveAt next source → source.avoidsPair a → name ≠ a →
        BadForward next source name last)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
  · intro _ _ _ _ hinj _ _ _ _ _ _
    cases hinj
    exact ⟨.top, .top, injectHead_top _⟩
  · intro _ atom _ hbare _ args hinj hstack _ _ _ _ _
    cases hinj with
    | atom _ hne =>
      have hb (i : Nat) (he : atom = .retract i) : args = [] := by
        have hm := injection_stack_eq hstack
        rw [hbare i he] at hm
        exact List.map_eq_nil_iff.mp hm
      refine ⟨⟨[], some atom, args⟩, .atom hb, ?_⟩
      simp [Head.injectRigid, hne, injection_stack_eq hstack]
  · intro next _ _ _ _ _ exposure ih source args hinj hstack hn ht hx hp hxp
    cases hinj with
    | target =>
      cases exposure with
      | atom =>
        refine ⟨⟨[], some (.rigid a), args⟩, .atom (by intro i hi; cases hi), ?_⟩
        simp [Head.injectRigid, injection_stack_eq hstack]
    | app hf hx' =>
      cases ht with
      | app ht ht' =>
        obtain ⟨h, hrun, he⟩ := ih _ _ hf (.cons hx' hstack) hn ht (.cons ht' hx)
          hp.1 (avoidCons.mpr ⟨hp.2, hxp⟩)
        exact ⟨h, .app hrun, he⟩
  · intro _ f x _ _ _ _ ih _ args hinj hstack hn _ hx _ hxp
    cases hinj
    obtain ⟨h, hrun, he⟩ := ih _ _ (.code f) (.cons (.code x) hstack) hn (.code f)
      (.cons (.code x) hx) trivial (avoidCons.mpr ⟨trivial, hxp⟩)
    exact ⟨h, .codeApp hrun, he⟩
  · intro _ _ _ _ _ _ _ _ ih _ _ hinj hstack hn _ hx _ hxp
    cases hinj
    rcases hstack with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hg, ⟨⟩ | ⟨harg, hstack⟩⟩⟩
    rw [avoidCons, avoidCons, avoidCons] at hxp
    obtain ⟨h, hrun, he⟩ := ih _ _ (.app (.app hf harg) (.app hg harg)) hstack hn
      (.app (.app hx.head hx.tail.tail.head) (.app hx.tail.head hx.tail.tail.head)) hx.tail.tail.tail
      ⟨⟨hxp.1, hxp.2.2.1⟩, ⟨hxp.2.1, hxp.2.2.1⟩⟩ hxp.2.2.2
    exact ⟨h, .s hrun, he⟩
  · intro _ _ _ _ _ _ _ ih _ _ hinj hstack hn _ hx _ hxp
    cases hinj
    rcases hstack with ⟨⟩ | ⟨harg, ⟨⟩ | ⟨_, hstack⟩⟩
    rw [avoidCons, avoidCons] at hxp
    obtain ⟨h, hrun, he⟩ := ih _ _ harg hstack hn hx.head hx.tail.tail hxp.1 hxp.2.2
    exact ⟨h, .k hrun, he⟩
  · intro _ _ _ _ _ _ ih _ _ hinj hstack hn _ hx _ hxp
    cases hinj
    rcases hstack with ⟨⟩ | ⟨harg, hstack⟩
    rw [avoidCons] at hxp
    obtain ⟨h, hrun, he⟩ := ih _ _ harg hstack hn hx.head hx.tail hxp.1 hxp.2
    exact ⟨h, .i hrun, he⟩
  · intro _ _ _ _ _ _ _ _ ih _ _ hinj hstack hn _ hx _ hxp
    cases hinj
    rcases hstack with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨hg, ⟨⟩ | ⟨harg, hstack⟩⟩⟩
    rw [avoidCons, avoidCons, avoidCons] at hxp
    obtain ⟨h, hrun, he⟩ := ih _ _ (.app hf (.app hg harg)) hstack hn
      (.app hx.head (.app hx.tail.head hx.tail.tail.head)) hx.tail.tail.tail
      ⟨hxp.1, hxp.2.1, hxp.2.2.1⟩ hxp.2.2.2
    exact ⟨h, .b hrun, he⟩
  · intro _ _ _ _ _ _ _ ih _ _ hinj hstack hn _ hx _ hxp
    cases hinj
    rcases hstack with ⟨⟩ | ⟨hf, ⟨⟩ | ⟨harg, hstack⟩⟩
    rw [avoidCons, avoidCons] at hxp
    obtain ⟨h, hrun, he⟩ := ih _ _ (.app (.app hf harg) harg) hstack hn
      (.app (.app hx.head hx.tail.head) hx.tail.head) hx.tail.tail ⟨⟨hxp.1, hxp.2.1⟩, hxp.2.1⟩ hxp.2.2
    exact ⟨h, .w hrun, he⟩
  · intro _ _ _ _ _ _ _ ih _ _ hinj hstack hn _ hx _ hxp
    cases hinj
    rcases hstack with ⟨⟩ | ⟨harg, ⟨⟩ | ⟨_, hstack⟩⟩
    rw [avoidCons, avoidCons] at hxp
    obtain ⟨h, hrun, he⟩ := ih _ _ harg hstack hn hx.head hx.tail.tail hxp.1 hxp.2.2
    exact ⟨h, .jLeft hrun, he⟩
  · intro _ _ _ _ _ _ _ ih _ _ hinj hstack hn _ hx _ hxp
    cases hinj
    rcases hstack with ⟨⟩ | ⟨_, ⟨⟩ | ⟨harg, hstack⟩⟩
    rw [avoidCons, avoidCons] at hxp
    obtain ⟨h, hrun, he⟩ := ih _ _ harg hstack hn hx.tail.head hx.tail.tail hxp.2.1 hxp.2.2
    exact ⟨h, .jRight hrun, he⟩
  · intro _ _ _ _ _ _ _ ih _ _ hinj hstack hn ht hx hp hxp
    cases hinj with
    | join hf _ =>
      cases ht with
      | join ht _ =>
        obtain ⟨h, hrun, he⟩ := ih _ _ hf hstack hn ht hx hp.1 hxp
        exact ⟨h, .joinLeft hrun, he⟩
  · intro _ _ _ _ _ _ _ ih _ _ hinj hstack hn ht hx hp hxp
    cases hinj with
    | join _ hf =>
      cases ht with
      | join _ ht =>
        obtain ⟨h, hrun, he⟩ := ih _ _ hf hstack hn ht hx hp.2 hxp
        exact ⟨h, .joinRight hrun, he⟩
  · intro next c xs _ _ hshort _ ih _ args hinj hstack hn _ hx _ hxp
    cases hinj
    have hlabel : Atom.rigid next ≠ .rigid a := fun he => (Nat.ne_of_gt hn) (Atom.rigid.inj he)
    obtain ⟨h, hrun, he⟩ := ih _ _ (.code c) (injection_stack_append hstack (.atom _ hlabel))
      (Nat.lt_of_lt_of_le hn (Nat.le_succ _)) (.code c)
      ((hx.weaken (Nat.le_succ _)).append (.cons (.atom _ (Nat.lt_succ_self _)) (.nil _)))
      trivial (avoidAppend.mpr ⟨hxp, avoidCons.mpr ⟨trivial, avoidNil _⟩⟩)
    have hlen : args.length = xs.length := by
      simpa only [List.length_map] using congrArg List.length (injection_stack_eq hstack)
    refine ⟨h.withBinder next, .etaCode (by rwa [hlen]) hrun, ?_⟩
    rw [Head.injectRigid_withBinder, he]
  · intro _ _ _ _ _ _ _ ih _ _ hinj hstack hn ht hx hp hxp
    cases hinj with
    | lam hb =>
      cases ht with
      | lam ht =>
        cases hstack with
        | cons ha hstack =>
          rw [avoidCons] at hxp
          have inj := Injection.ofEq ((Expr.injectRigid_beta _ _ a).trans (by rw [hb.eq, ha.eq]))
          obtain ⟨h, hrun, he⟩ := ih _ _ inj hstack hn (ht.beta hx.head) hx.tail
            (avoidBeta hp hxp.1) hxp.2
          exact ⟨h, .beta hrun, he⟩
  · intro next body _ _ _ ih _ _ hinj hstack hn ht _ hp _
    cases hinj with
    | @lam _ body₀ body hb =>
      cases ht with
      | lam ht =>
        cases hstack
        have inj : Injection a (body₀.beta (.atom (.rigid next))) (body.beta (.atom (.rigid next))) :=
          Injection.ofEq ((Expr.injectRigid_beta _ _ a).trans (by
            simp only [hb.eq, Expr.injectRigid, Nat.ne_of_gt hn, ite_false]))
        obtain ⟨h, hrun, he⟩ := ih _ _ inj .nil (Nat.lt_of_lt_of_le hn (Nat.le_succ _))
          ((ht.weaken (Nat.le_succ _)).beta (.atom (.rigid next) (Nat.lt_succ_self _))) (.nil _)
          (avoidBeta hp (show (Expr.atom (.rigid next) : Expr 0).avoidsPair a from trivial))
          (avoidNil _)
        exact ⟨h.withBinder next, .lambda hrun, by rw [Head.injectRigid_withBinder, he]⟩
  · intro next _ _ _ _ _ ih _ _ hinj hstack hn ht hx hp hxp
    cases hinj with
    | bind hb =>
      cases ht with
      | bind ht =>
        have inj := Injection.ofEq ((Expr.injectRigid_openPair _ next a).trans (by rw [hb.eq]))
        obtain ⟨h, hrun, he⟩ := ih _ _ inj hstack (Nat.lt_of_lt_of_le hn (Nat.le_succ _))
          ht.openPair (hx.weaken (Nat.le_succ _)) (avoidOpenPair hp (Nat.ne_of_gt hn)) hxp
        exact ⟨h, .bind hrun, he⟩
  · intro _ b _ _ _ _ _ hmis ih _ _ hinj hstack hn _ hx hp hxp
    cases hinj
    cases hstack with
    | cons ha hstack =>
      rw [avoidCons] at hxp
      obtain ⟨h, hrun, he⟩ := ih _ _ ha .nil hn hx.head (.nil _) hxp.1 (avoidNil _)
      exact ⟨.top, .mismatch hrun (fun hm => hmis (he ▸ (Head.injectRigid_matches hp).mpr hm)), injectHead_top _⟩
  · intro _ b _ _ mid _ z payload fields _ _ hlen _ iht ihx _ _ hinj hstack hn _ hx hp hxp
    cases hinj
    cases hstack with
    | cons ha hstack =>
      rw [avoidCons] at hxp
      obtain ⟨h, hrun, he⟩ := iht _ _ ha .nil hn hx.head (.nil _) hxp.1 (avoidNil _)
      have hs := hrun.live hx.head (.nil _)
      have hhead := inject_sec_inv hp (congrArg Head.atom he)
      rw [show h = ⟨h.binders, some (.sec b), h.args⟩ from by cases h; simp_all, injectHead_sec] at he
      have hz : h.binders = z := congrArg Head.binders he
      have hf := congrArg Head.args he
      cases hargs : h.args with
      | nil => simp [hargs] at hf
      | cons x ys =>
        have hv : h = ⟨z, some (.sec b), x :: ys⟩ := by cases h; simp_all
        rw [hargs, List.map_cons, List.cons.injEq] at hf
        have hnz : a ∉ z := hz ▸ headNoCapture hs hn
        have hscope : Head.Live _ mid ⟨z, some (.sec b), x :: ys⟩ := hv ▸ hs
        have ⟨havoid, _⟩ := inject_exposes hrun a hn hx.head (.nil _) hxp.1 (avoidNil _)
        have hax := (avoidCons.mp (hargs ▸ havoid.args)).1
        have inj := Injection.ofEq ((Expr.injectRigid_round x a z hnz).trans (by rw [hf.1]))
        obtain ⟨result, hres, her⟩ := ihx _ _ inj hstack (Nat.lt_of_lt_of_le hn hs.advance)
          (hscope.args.head.round _) (hx.tail.weaken hs.advance) (Expr.avoidsPair_round hax _) hxp.2
        have hylen : ys.length = z.length := by rw [← List.length_map (Expr.injectRigid a), hf.2, hlen]
        exact ⟨result, .payload (hv ▸ hrun) hylen hres, her⟩
  · intro _ b _ _ mid _ z payload fields i arg name _ hlen harg hname _ iht ihbad _ _ hinj hstack hn _ hx hp hxp
    cases hinj
    cases hstack with
    | cons ha _ =>
      rw [avoidCons] at hxp
      obtain ⟨h, hrun, he⟩ := iht _ _ ha .nil hn hx.head (.nil _) hxp.1 (avoidNil _)
      have hs := hrun.live hx.head (.nil _)
      have hhead := inject_sec_inv hp (congrArg Head.atom he)
      rw [show h = ⟨h.binders, some (.sec b), h.args⟩ from by cases h; simp_all, injectHead_sec] at he
      have hz : h.binders = z := congrArg Head.binders he
      have hf := congrArg Head.args he
      cases hargs : h.args with
      | nil => simp [hargs] at hf
      | cons x ys =>
        have hv : h = ⟨z, some (.sec b), x :: ys⟩ := by cases h; simp_all
        rw [hargs, List.map_cons, List.cons.injEq] at hf
        have hscope : Head.Live _ mid ⟨z, some (.sec b), x :: ys⟩ := hv ▸ hs
        have ⟨havoid, _⟩ := inject_exposes hrun a hn hx.head (.nil _) hxp.1 (avoidNil _)
        have hav := (avoidCons.mp (hargs ▸ havoid.args)).2
        have hnm := (hscope.fresh name (List.mem_of_getElem? hname)).1
        have hnz : a ∉ z.filter (· != name) := fun hm => headNoCapture hscope hn (List.mem_filter.mp hm).1
        have hi := harg
        rw [← hf.2, List.getElem?_map] at hi
        cases hget : ys[i]? with
        | none => simp [hget] at hi
        | some y =>
          have hargEq : y.injectRigid a = arg := by simpa [hget] using hi
          have hym := List.mem_of_getElem? hget
          have inj := Injection.ofEq ((Expr.injectRigid_round y a _ hnz).trans (by rw [hargEq]))
          have hbad := ihbad _ inj (Nat.lt_of_lt_of_le hn hs.advance)
            ((hscope.args.tail y hym).round _) (Expr.avoidsPair_round (hav y hym) _)
            (Nat.ne_of_gt (Nat.lt_of_lt_of_le hn hnm))
          have hylen : ys.length = z.length := by rw [← List.length_map (Expr.injectRigid a), hf.2, hlen]
          exact ⟨.top, .forwarding (hv ▸ hrun) hylen hget hname hbad, injectHead_top _⟩
  · intro _ _ name _ _ _ hne ih source hinj hn ht hp hname
    obtain ⟨h, hrun, he⟩ := ih source [] hinj .nil hn ht (.nil _) hp (avoidNil _)
    exact .mismatch hrun ((Head.injectRigid_rigid hname).mp (he ▸ hne))
  · intro _ _ name mid _ _ i arg target _ hhead hlen harg htarget _ iht ihbad source hinj hn ht hp hname
    obtain ⟨h, hrun, he⟩ := iht source [] hinj .nil hn ht (.nil _) hp (avoidNil _)
    have hs := hrun.live ht (.nil _)
    obtain ⟨havoid, _⟩ := inject_exposes hrun a hn ht (.nil _) hp (avoidNil _)
    have hrig := (inject_rigid_inv (he ▸ hhead)).1
    rw [injectHead_rigid hname hrig] at he
    have hz := congrArg Head.binders he
    change h.binders = _ at hz
    have hf : h.args.map (Expr.injectRigid a) = _ := congrArg Head.args he
    rw [← hz] at htarget
    have hnm := (hs.fresh target (List.mem_of_getElem? htarget)).1
    have hnz : a ∉ h.binders.filter (· != target) := fun hm => headNoCapture hs hn (List.mem_filter.mp hm).1
    rw [← hf, List.getElem?_map] at harg
    cases hget : h.args[i]? with
    | none => simp [hget] at harg
    | some y =>
      have hargEq : y.injectRigid a = arg := by simpa [hget] using harg
      have hym := List.mem_of_getElem? hget
      have inj := Injection.ofEq ((Expr.injectRigid_round y a _ hnz).trans (by rw [hargEq, hz]))
      have hbad := ihbad _ inj (Nat.lt_of_lt_of_le hn hs.advance)
        ((hs.args y hym).round _) (Expr.avoidsPair_round (havoid.args y hym) _)
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le hn hnm))
      have hlen' : h.args.length = h.binders.length := by
        rw [← List.length_map (Expr.injectRigid a), hf, hlen, hz]
      exact .field hrun hrig hlen' hget htarget hbad

private theorem inverse_bad {next last name a : Nat} {source t : Expr 0}
    (run : BadForward next t name last) (hinj : Injection a source t)
    (hn : a < next) (ht : LiveAt next source) (hp : source.avoidsPair a) (hname : name ≠ a) :
    BadForward next source name last := by
  refine BadForward.rec (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun next t name last _ => ∀ source, Injection a source t →
      a < next → LiveAt next source → source.avoidsPair a → name ≠ a →
        BadForward next source name last)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ run
    source hinj hn ht hp hname
  all_goals try solve | intros; exact True.intro
  · intro _ _ name _ _ hr hne _ source hinj hn ht hp hname
    obtain ⟨h, hrun, he⟩ := inverse_exposes hr a source [] hinj .nil hn ht (.nil _) hp (avoidNil _)
    exact .mismatch hrun ((Head.injectRigid_rigid hname).mp (he ▸ hne))
  · intro _ _ name mid _ _ i arg target hr hhead hlen harg htarget _ _ ihbad source hinj hn ht hp hname
    obtain ⟨h, hrun, he⟩ := inverse_exposes hr a source [] hinj .nil hn ht (.nil _) hp (avoidNil _)
    have hs := hrun.live ht (.nil _)
    obtain ⟨havoid, _⟩ := inject_exposes hrun a hn ht (.nil _) hp (avoidNil _)
    have hrig := (inject_rigid_inv (he ▸ hhead)).1
    rw [injectHead_rigid hname hrig] at he
    have hz := congrArg Head.binders he
    change h.binders = _ at hz
    have hf : h.args.map (Expr.injectRigid a) = _ := congrArg Head.args he
    rw [← hz] at htarget
    have hnm := (hs.fresh target (List.mem_of_getElem? htarget)).1
    have hnz : a ∉ h.binders.filter (· != target) := fun hm => headNoCapture hs hn (List.mem_filter.mp hm).1
    rw [← hf, List.getElem?_map] at harg
    cases hget : h.args[i]? with
    | none => simp [hget] at harg
    | some y =>
      have hargEq : y.injectRigid a = arg := by simpa [hget] using harg
      have hym := List.mem_of_getElem? hget
      have inj := Injection.ofEq ((Expr.injectRigid_round y a _ hnz).trans (by rw [hargEq, hz]))
      have hbad := ihbad _ inj (Nat.lt_of_lt_of_le hn hs.advance)
        ((hs.args y hym).round _) (Expr.avoidsPair_round (havoid.args y hym) _)
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le hn hnm))
      have hlen' : h.args.length = h.binders.length := by
        rw [← List.length_map (Expr.injectRigid a), hf, hlen, hz]
      exact .field hrun hrig hlen' hget htarget hbad

/-- A test using the section of BOT at a reserved pair name detects
exactly the finite structural defects relative to the replaced rigid name. -/
theorem fresh_section_test_iff {next a : Nat} {t : Expr 0}
    (ht : LiveAt next t) (ha : a < next) (hp : t.avoidsPair a) :
    Converges next (.app (.atom (.retract a)) (t.injectRigid a)) ↔
      ∃ last, BadForward next t a last := by
  refine ⟨?_, fun ⟨last, h⟩ => ⟨last, .top, h.fresh_section_test ht ha hp⟩⟩
  rintro ⟨last, _, hrun⟩
  have inv {mid h} (hr : Exposes next (t.injectRigid a) [] mid h) :=
    inverse_exposes hr a t [] (Injection.ofExpr a t) .nil ha ht (.nil _) hp (avoidNil _)
  cases hrun with
  | app hrun =>
    cases hrun with
    | atom hn => cases hn a rfl
    | mismatch hr hne =>
      obtain ⟨h, h₀, he⟩ := inv hr
      obtain ⟨hav, _⟩ := inject_exposes h₀ a ha ht (.nil _) hp (avoidNil _)
      refine ⟨last, .mismatch h₀ ?_⟩
      by_cases hh : h.atom = some (.rigid a)
      · exact Or.inr (fun hl => hne (he ▸ (inject_matches_target h a hav).mpr ⟨hh, hl⟩))
      · exact Or.inl hh
    | @payload _ _ _ _ mid _ z payload fields _ hr hlen hx =>
      obtain ⟨h, h₀, he⟩ := inv hr
      obtain ⟨hav, _⟩ := inject_exposes h₀ a ha ht (.nil _) hp (avoidNil _)
      have hm := (inject_matches_target h a hav).mp (he ▸ ⟨rfl, by simp [hlen]⟩)
      simp only [Head.injectRigid, hm.1, ite_true] at he
      have hbot : payload = .code .bot := by
        have hargs := congrArg Head.args he
        exact (List.cons.inj hargs).1.symm
      subst payload
      change Exposes mid (.code .bot) [] last _ at hx
      cases hx with
      | etaCode hs _ => exact (Nat.not_lt_zero _ hs).elim
    | @forwarding _ _ _ _ mid _ z payload fields i arg name hr hlen harg hname hbad =>
      obtain ⟨h, h₀, he⟩ := inv hr
      have hs := h₀.live ht (.nil _)
      obtain ⟨hav, _⟩ := inject_exposes h₀ a ha ht (.nil _) hp (avoidNil _)
      have hm := (inject_matches_target h a hav).mp (he ▸ ⟨rfl, by simp [hlen]⟩)
      simp only [Head.injectRigid, hm.1, ite_true] at he
      have hz := congrArg Head.binders he
      change h.binders = z at hz
      have hf := (List.cons.inj (congrArg Head.args he)).2
      rw [← hz] at hname
      have hnew := (hs.fresh name (List.mem_of_getElem? hname)).1
      have hnz : a ∉ h.binders.filter (· != name) := fun hm => headNoCapture hs ha (List.mem_filter.mp hm).1
      rw [← hf, List.getElem?_map] at harg
      cases hget : h.args[i]? with
      | none => simp [hget] at harg
      | some y =>
        have hargEq : y.injectRigid a = arg := by simpa [hget] using harg
        have hym := List.mem_of_getElem? hget
        have inj := Injection.ofEq ((Expr.injectRigid_round y a _ hnz).trans (by rw [hargEq, hz]))
        have hbad' := inverse_bad hbad inj (Nat.lt_of_lt_of_le ha hs.advance)
          ((hs.args y hym).round _) (Expr.avoidsPair_round (hav.args y hym) _)
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le ha hnew))
        exact ⟨last, .field h₀ hm.1 hm.2 hget hname hbad'⟩

private theorem fresh_of_live {a n : Nat} {t : Expr n} (ht : LiveAt a t) :
    t.avoidsPair a ∧ t.injectRigid a = t := by
  induction ht with
  | var | code => exact ⟨trivial, rfl⟩
  | atom x hx =>
    cases x with
    | rigid b =>
      change b < a at hx
      exact ⟨trivial, by simp [Expr.injectRigid, Nat.ne_of_lt hx]⟩
    | sec b | retract b => exact ⟨Nat.ne_of_lt hx, rfl⟩
  | app _ _ hf hx | join _ _ hf hx =>
    exact ⟨⟨hf.1, hx.1⟩, by simp only [Expr.injectRigid, hf.2, hx.2]⟩
  | lam _ h | bind _ h => exact ⟨h.1, by simp only [Expr.injectRigid, h.2]⟩

/-- A name absent before the run and reserved below its fresh supply
cannot become a matching section head. -/
theorem Exposes.not_matches_of_fresh_pair {next last a : Nat} {t : Expr 0} {h : Head}
    (run : Exposes next t [] last h) (ht : LiveAt a t) (ha : a < next) : ¬ h.matches a :=
  fun hm => (inject_exposes run a ha (ht.weaken (Nat.le_of_lt ha)) (.nil _) (fresh_of_live ht).1
    (avoidNil a)).1.section_avoided hm.1

/-- Exposing the body with a fresh section has the same head derivation
as opening it with a rigid variable, up to injection of that variable. -/
theorem Exposes.unseal {next last : Nat} {b : Expr 1} {h : Head}
    (run : Exposes (next + 1) (b.beta (.testSection next)) [] last h)
    (hb : LiveAt next b) :
    ∃ original, Exposes (next + 1) (b.beta (.atom (.rigid next))) [] last original ∧
      original.injectRigid next = h := by
  let source := b.beta (.atom (.rigid next))
  have ht : LiveAt (next + 1) source := (hb.weaken (Nat.le_succ _)).beta (.atom _ (Nat.lt_succ_self _))
  have hav : source.avoidsPair next := avoidBeta (fresh_of_live hb).1 trivial
  have he : source.injectRigid next = b.beta (.testSection next) := by
    rw [Expr.injectRigid_beta, (fresh_of_live hb).2]
    simp [Expr.injectRigid]
  exact inverse_exposes run next source [] (Injection.ofEq he) .nil (Nat.lt_succ_self _)
    ht (.nil _) hav (avoidNil _)

private def forwardingContext (a : Nat) : Context 1 0 :=
  .appRight (.atom (.retract a)) (.appLeft (.lam .hole) (.testSection a))

private theorem retract_beta_head (a next last : Nat) (t : Expr 1) (x : Expr 0) (h : Head) :
    Exposes next (retract a (.app (.lam t) x)) [] last h ↔
      Exposes next (retract a (t.beta x)) [] last h := by
  apply retract_congr_input_head
  intro mid input
  exact ⟨fun he => by cases he with | app he => cases he with | beta he => exact he,
    fun he => .app (.beta he)⟩

private theorem forwardingContext_observes (t : Expr 1) {a : Nat} (ha : t.nameBound ≤ a) :
    Observes ((forwardingContext a).fill t) ↔
      Converges (a + 1) (retract a (t.beta (.testSection a))) := by
  change Converges (retract a (.app (.lam t) (.testSection a))).nameBound
    (retract a (.app (.lam t) (.testSection a))) ↔ _
  have hbound : (retract a (.app (.lam t) (.testSection a))).nameBound = a + 1 := by
    simp [retract, Expr.testSection, Expr.nameBound, Nat.max_eq_right (Nat.le_succ_of_le ha)]
  simp only [hbound, Converges, retract_beta_head]

/-- A finite forwarding defect refutes contextual comparison with the
ordinary variable. The closing context binds that variable to a fresh
section of BOT and tests the result with the matching retraction. -/
theorem BadForward.not_less_var {t : Expr 1} {a last : Nat} (ha : t.nameBound ≤ a)
    (h : BadForward (a + 1) (t.beta (.atom (.rigid a))) a last) :
    ¬ Less t (.var 0) := by
  intro hle
  have ht := LiveAt.of_bound ha
  have hbody := (ht.weaken (Nat.le_succ a)).beta (.atom (.rigid a) (Nat.lt_succ_self _))
  obtain ⟨hfresh, hinj⟩ := fresh_of_live ht
  have hinj' : (t.beta (.atom (.rigid a))).injectRigid a = t.beta (.testSection a) := by
    rw [Expr.injectRigid_beta, hinj]
    simp [Expr.injectRigid]
  have hr := h.fresh_section_test hbody (Nat.lt_succ_self _)
    (avoidBeta hfresh (show (Expr.atom (.rigid a) : Expr 0).avoidsPair a from trivial))
  rw [hinj'] at hr
  have hobs := (forwardingContext_observes t ha).mpr ⟨last, .top, hr⟩
  have hvar := (forwardingContext_observes (.var 0) (Nat.zero_le a)).mp
    (hle (forwardingContext a) hobs)
  exact retract_sectionBot_not_converges a _ hvar

/-- The nominal form of `SEMI (λz. t) BOT` introduces a fresh pair. -/
def semiTest (t : Expr 1) : Expr 0 :=
  .bind (.app (.var 1) (.app ((.lam t : Expr 0).rename Fin.elim0)
    (.app (.var 0) (.code .bot))))

theorem BadForward.semiTest_exposes_top {t : Expr 1} {a last : Nat} (ha : t.nameBound ≤ a)
    (h : BadForward (a + 1) (t.beta (.atom (.rigid a))) a last) :
    Exposes a (semiTest t) [] last .top := by
  have ht := LiveAt.of_bound ha
  have hb := (ht.weaken (Nat.le_succ a)).beta (.atom (.rigid a) (Nat.lt_succ_self _))
  obtain ⟨hfresh, hinj⟩ := fresh_of_live ht
  have hi : (t.beta (.atom (.rigid a))).injectRigid a = t.beta (.testSection a) := by
    rw [Expr.injectRigid_beta, hinj]
    simp [Expr.injectRigid]
  have hr := h.fresh_section_test hb (Nat.lt_succ_self _)
    (avoidBeta hfresh (show (Expr.atom (.rigid a) : Expr 0).avoidsPair a from trivial))
  rw [hi] at hr
  have hclose : (((.lam t : Expr 0).rename (Fin.elim0 : Fin 0 → Fin 2)).openPair a) = .lam t := by
    rw [Expr.openPair, Expr.subst_after_rename]
    have hid : (fun i : Fin 0 => Fin.cases (.atom (.sec a)) (fun _ => .atom (.retract a))
        (Fin.elim0 (α := Fin 2) i)) = Expr.var := funext (fun i => Fin.elim0 i)
    rw [hid, Expr.subst_identity]
  apply Exposes.bind
  change Exposes (a + 1)
    (retract a (.app (((.lam t : Expr 0).rename Fin.elim0).openPair a) (.testSection a))) [] last .top
  rw [hclose, retract_beta_head]
  exact hr

theorem semiTest_converges_iff (t : Expr 1) {a : Nat} (ha : t.nameBound ≤ a) :
    Converges a (semiTest t) ↔
      ∃ last, BadForward (a + 1) (t.beta (.atom (.rigid a))) a last := by
  have ht := LiveAt.of_bound ha
  obtain ⟨hfresh, hinj⟩ := fresh_of_live ht
  have hb := (ht.weaken (Nat.le_succ a)).beta (.atom (.rigid a) (Nat.lt_succ_self _))
  have hav := avoidBeta hfresh
    (show (Expr.atom (.rigid a) : Expr 0).avoidsPair a from trivial)
  have hr := fresh_section_test_iff hb (Nat.lt_succ_self a) hav
  rw [Expr.injectRigid_beta, hinj] at hr
  simp only [Expr.injectRigid, ite_true] at hr
  have hclose :
      (((.lam t : Expr 0).rename (Fin.elim0 : Fin 0 → Fin 2)).openPair a) = .lam t := by
    rw [Expr.openPair, Expr.subst_after_rename]
    have hid : (fun i : Fin 0 => Fin.cases (.atom (.sec a)) (fun _ => .atom (.retract a))
        (Fin.elim0 (α := Fin 2) i)) = Expr.var := funext (fun i => Fin.elim0 i)
    rw [hid, Expr.subst_identity]
  have he : Converges a (semiTest t) ↔
      Converges (a + 1) (retract a (.app (.lam t) (.testSection a))) := by
    have hopen : (Expr.app (.var 1) (.app ((.lam t : Expr 0).rename Fin.elim0)
        (.app (.var 0) (.code .bot)))).openPair a =
        retract a (.app (.lam t) (.testSection a)) := by
      change retract a (.app (((.lam t : Expr 0).rename Fin.elim0).openPair a) (.testSection a)) = _
      rw [hclose]
    constructor
    · rintro ⟨last, h, he⟩
      cases he with
      | bind he => exact ⟨last, h, hopen ▸ he⟩
    · rintro ⟨last, h, he⟩
      exact ⟨last, h, .bind (hopen.symm ▸ he)⟩
  rw [he]
  change Converges (a + 1) (retract a (t.beta (.testSection a))) ↔ _ at hr
  simpa only [Converges, retract_beta_head] using hr

end Hstar.GenericABind
