module

public import Hstar.Oracle.RelativeCollection
public import Hstar.Oracle.LocalReflection
import Hstar.Oracle.CompletedOrder
import Hstar.Oracle.KernelOrder
import Hstar.Oracle.QueryPrograms

/-! # From reflection at one level to complementation

Two programs disagree on zero membership just when their strictness
tests differ. A failure at a generated point is a single equation with
a selector. Hence one rank-one witness suffices for the whole complement.
-/

@[expose] public noncomputable section
namespace Hstar.Observation.Completion.Reflection
open Shallow Generation
open Shallow.Basis (concrete push_at hd_pair tl_pair)
local notation "K" => embed (Algebra.denote Term.k)
local notation "C" => embed (Algebra.denote Term.c)
local notation "S" => embed (Algebra.denote Term.s)
local notation "BOT" => embed (⊥ : Behavior)
local notation "TOP" => embed (Top.top : Behavior)
local notation "DIV" => embed Behavior.div

variable {M : Completion → Prop} {z s k : Completion}

namespace Query

/-- Deny every instance over the enumeration. -/
def forbid (p : Query) (e : Completion) :=
  let v := comp concrete.hd concrete.tl
  let sel := comp concrete.tl concrete.tl
  let check := eq (comp (app C (guard e)) sel) (comp box v)
  (check.meet (p.pull (concrete.push v concrete.hd))).exclude

theorem forbid_at (p : Query) {D : Completion → Prop} {e : Completion}
    (he : Enumerates D e) (hs : Selectable D) (x : Completion) :
    (p.forbid e).Accepts x ↔ ∀ y, D y → ¬ p.Accepts (pair y x) := by
  simp only [forbid, exclude_at, meet_at, pull_at, eq_at, push_at, comp_apply, hd_pair, tl_pair]
  constructor
  · intro h y hy bad
    obtain ⟨q,hq⟩ := (select_box_iff he hs y).mpr hy
    specialize h (pair y q)
    rw [hd_pair, tl_pair] at h
    exact h ⟨hq,bad⟩
  rintro h w ⟨hw,hp⟩
  exact h _ ((select_box_iff he hs _).mp ⟨_,hw⟩) hp

theorem forbid_rank (p : Query) (e : Completion) : (p.forbid e).rank = p.rank + 1 := by
  simp [forbid, meet, pull, eq, exclude]

theorem forbid_mem (m : ClosedPrograms M) {p : Query} {e : Completion}
    (mp : M p.body) (me : M e) : M (p.forbid e).body := by
  let v := comp concrete.hd concrete.tl
  have mv : M v := m.compose m.hd m.tl
  apply m.exclude_mem
  apply m.meet_mem
  · exact m.push (m.compose (m.ap (m.finite _) (m.ap (m.finite _) me))
      (m.compose m.tl m.tl)) (m.compose m.boxed mv)
  exact m.pull_mem mp (m.push mv m.hd)

end Query

def complementCheck (e p : Completion) :=
  (Query.eq (comp DIV (comp p concrete.hd))
    (comp DIV (app (app S concrete.tl) concrete.hd))).forbid e

theorem div_apart (x y : Completion) :
    app DIV x ≠ app DIV y ↔ (y = BOT ↔ x ≠ BOT) := by
  have ne : BOT ≠ TOP := fun e => Behavior.bot_ne_top (embedding.injective e)
  by_cases hx : x = BOT <;> by_cases hy : y = BOT
  · simp [hx,hy]
  · rw [Kernel.nonzero hy, hx, app_embed, Behavior.div_bot]
    simp [ne,hy]
  · rw [Kernel.nonzero hx, hy, app_embed, Behavior.div_bot]
    simp [Ne.symm ne,hx]
  rw [Kernel.nonzero hx, Kernel.nonzero hy]
  simp [hy,hx]

theorem complementCheck_at (h : Splits z s k) (p q : Completion) :
    (complementCheck (orbit z s) p).Accepts q ↔
      ∀ x, Data z s x → (app q x = BOT ↔ app p x ≠ BOT) := by
  simp only [complementCheck, Query.forbid_at _ (orbit_enumerates z s) h.selectable,
    Query.eq_at, comp_apply, hd_pair, tl_pair, subs_apply, ← ne_eq, div_apart]
  rfl

theorem reflects_complements (h : Splits z s k) (m : ClosedPrograms M)
    (hz : M z) (hs : M s) (r : ReflectsAt M 1) : RelativeComplements M (Data z s) := by
  intro p mp
  let c := complementCheck (orbit z s) p
  have mc : M c.body := Query.forbid_mem m
    (p := Query.eq (comp DIV (comp p concrete.hd))
      (comp DIV (app (app S concrete.tl) concrete.hd)))
    (m.push (m.compose (m.finite _) (m.compose mp m.hd))
      (m.compose (m.finite _) (m.ap (m.ap (m.finite _) m.tl) m.hd))) (m.enumeration hz hs)
  obtain ⟨q,hq⟩ := hasKernels_iff.mpr h.selectable.isolated (fun x => app p x ≠ BOT)
  have check : c.Accepts q := (complementCheck_at h p q).mpr hq
  obtain ⟨a,ma,ha⟩ := r _ mc ⟨q,check⟩
  exact ⟨a,ma,(complementCheck_at h _ _).mp ha⟩

theorem reflects_tables (h : Splits z s k) (m : ClosedPrograms M)
    (hz : M z) (hs : M s) (hk : M k) (r : ReflectsAt M 1) : RelativeTables M z s k :=
  (relative_tables_iff h m hz hs hk).mpr (reflects_complements h m hz hs r)

end Hstar.Observation.Completion.Reflection
