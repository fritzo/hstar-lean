module

public import Hstar.Oracle.RowFactor
public import Hstar.Oracle.RowZFC

/-! # Direct image as an action on one membership table

A named relation acts on sets if its composite with membership factors
back through membership. The factor is unique. The relations admitting
such actions are exactly the named relations with small rows.
-/

@[expose] public section
namespace Hstar.Membership.Relations
universe u
variable {α : Type u}
local infixr:75 " ⋆ " => mul

def Acts (e : Rel α) (ok : Rel α → Prop) (r f : Rel α) :=
  ok r ∧ ok f ∧ Mapping f ∧ f ⋆ rev e = rev e ⋆ r

variable {e r s f g : Rel α} {ok : Rel α → Prop}

theorem Mapping.single (m : Mapping r) : Single r := m.1

theorem id_map : Mapping (@Eq α) :=
  ⟨by rintro _ _ _ rfl rfl; rfl,fun x => ⟨x,rfl⟩⟩

theorem Acts.mul (a : Acts e ok r f) (b : Acts e ok s g) (k : Basis e ok) :
    Acts e ok (r ⋆ s) (f ⋆ g) := by
  refine ⟨k.comp a.1 b.1,k.comp a.2.1 b.2.1,a.2.2.1.mul b.2.2.1,?_⟩
  rw [assoc,b.2.2.2,← assoc,a.2.2.2,assoc]

theorem Acts.unique (a : Acts e ok r f) (b : Acts e ok r g) (k : Basis e ok) : f = g :=
  k.cancel a.2.2.1 b.2.2.1 (a.2.2.2.trans b.2.2.2.symm)

namespace Universe
variable (h : Universe e ok)
include h

theorem identity : Acts e ok Eq Eq := by
  refine ⟨h.eq,h.eq,id_map,?_⟩
  apply same
  simp [mul]

theorem action (p : ok r) (j : Single r) : ∃ f, Acts e ok r f :=
  let ⟨f,i,m,k⟩ := h.images_iff.mp h.maps r p j
  ⟨f,p,i,m,k⟩

theorem flatten : ∃ u, Acts e ok (rev e) u :=
  let ⟨f,i,m,k⟩ := (h.factor (h.comp h.rows h.rows)).mpr h.union
  ⟨f,h.rows,i,m,k⟩

theorem powerMap : Factors ok (rev e) (contains (rev e) (rev e)) :=
  (h.factor (h.contains_ok h.rows h.rows)).mpr h.power

theorem singletonMap : Factors ok (rev e) Eq :=
  (h.factor h.eq).mpr fun x => by
    obtain ⟨y,j⟩ := h.pair h.maps h.limit x x
    exact ⟨y,fun u => (j u).trans (or_self_iff.trans eq_comm)⟩

theorem acts_iff : (∃ f, Acts e ok r f) ↔ Factors ok (rev e) r := by
  constructor
  · rintro ⟨f,_,k,m,d⟩
    obtain ⟨b,j,l,t⟩ := h.singletonMap
    refine ⟨b ⋆ f,h.comp j k,l.mul m,?_⟩
    rw [assoc,d,← assoc,t]
    apply same
    simp [mul]
  rintro ⟨g,j,m,d⟩
  obtain ⟨f,a⟩ := h.action j m.1
  obtain ⟨u,b⟩ := h.flatten
  rw [← d]
  exact ⟨_,a.mul b h.toBasis⟩

theorem small_comp
    (k : Factors ok (rev e) r) (l : Factors ok (rev e) s) :
    Factors ok (rev e) (r ⋆ s) := by
  obtain ⟨_,a⟩ := h.acts_iff.mpr k
  obtain ⟨_,b⟩ := h.acts_iff.mpr l
  exact h.acts_iff.mp ⟨_,a.mul b h.toBasis⟩

theorem faithful (a : Acts e ok r f) (b : Acts e ok s f) : r = s := by
  obtain ⟨c,_,_,t⟩ := h.singletonMap
  have k := congrArg (mul c) (a.2.2.2.symm.trans b.2.2.2)
  rw [← assoc,← assoc,t] at k
  simpa [mul,funext_iff] using k

/-- Direct image commutes with flattening. -/
theorem natural {u} (a : Acts e ok r f) (b : Acts e ok f g)
    (d : Acts e ok (rev e) u) : g ⋆ u = u ⋆ f := by
  have k := b.mul d h.toBasis
  rw [a.2.2.2] at k
  exact k.unique (d.mul a h.toBasis) h.toBasis

omit h in
/-- Acting on singletons recovers the original relation, including empty rows. -/
theorem unit {c} (a : Acts e ok r f) (k : c ⋆ rev e = Eq) :
    (c ⋆ f) ⋆ rev e = r := by
  rw [assoc,a.2.2.2,← assoc,k]
  apply same
  simp [mul]

end Universe
end Hstar.Membership.Relations
