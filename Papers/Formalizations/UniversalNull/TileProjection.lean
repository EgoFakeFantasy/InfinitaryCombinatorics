import Formalizations.UniversalNull.PositiveProjection

/-! The two coordinate projections of a normalized relative product.
The left projection also has to account for the current right condition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set InfinitaryCombinatorics.Forcing SamplerState
open scoped InfinitaryCombinatorics.Forcing ENNReal

namespace Relative
universe u

variable {M A W : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    [CompleteBooleanAlgebra W] (f : CompleteLatticeHom M A) (g : CompleteLatticeHom M W)
    (fi : Function.Injective f) (gi : Function.Injective g)

abbrev foot (a : A) := g (project f a)
abbrev ProductOrder := Tile (foot f g)
abbrev ProductBA := Completion (ProductOrder f g)

theorem proj_gc {R S : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra S]
    (i : CompleteLatticeHom R S) : GaloisConnection (project i) i :=
  fun _ _ => project_le i

theorem foot_zero (a : A) (t : W) :
    t ⊓ foot f g a = ⊥ ↔ a ⊓ f (project g t) = ⊥ := by
  rw [foot,inf_comm,← project_inf_eq_bot g,inf_comm,project_inf_eq_bot f,inf_comm]

theorem footprint (p : ProductOrder f g) : p.val.1 ⊓ f (project g p.val.2) ≠ ⊥ := by
  rw [ne_eq,← foot_zero f g,inf_eq_left.mpr p.property.2]
  exact p.property.1

def leftCoord (p : ProductOrder f g) : Positive A :=
  ⟨_,footprint f g p⟩

def rightCoord (p : ProductOrder f g) : Positive W :=
  ⟨_,p.property.1⟩

include fi in
theorem right_projection : IsProjection (rightCoord f g) where
  mono := fun _ _ h => h.2
  dense t := by
    have e : foot f g ⊤ = ⊤ := by
      rw [foot,← map_top f,project_map f fi,map_top]
    exact ⟨⟨(⊤,t.val),t.property,show t.val ≤ foot f g ⊤ by rw [e]; exact le_top⟩,le_rfl⟩
  lift p t h := ⟨⟨(p.val.1,t.val),t.property,(show t.val ≤ p.val.2 from h).trans p.property.2⟩,
    ⟨le_rfl,h⟩,le_rfl⟩

include gi in
theorem foot_ne {a : A} (h : a ≠ ⊥) : foot f g a ≠ ⊥ := by
  intro zero
  have e : project f a = ⊥ := gi (zero.trans (map_bot g).symm)
  exact h (bot_unique ((le_map_project f a).trans_eq (by rw [e,map_bot])))

include gi in
theorem left_projection : IsProjection (leftCoord f g) where
  mono := fun _ _ h => inf_le_inf h.1 (OrderHomClass.mono f ((proj_gc g).monotone_l h.2))
  dense a := ⟨⟨(a.val,foot f g a.val),foot_ne f g gi a.property,le_rfl⟩,inf_le_left⟩
  lift p a h := by
    have l : a.val ≤ p.val.1 ⊓ f (project g p.val.2) := h
    have nz : p.val.2 ⊓ foot f g a.val ≠ ⊥ := by
      rw [ne_eq,foot_zero f g,inf_eq_left.mpr (l.trans inf_le_right)]
      exact a.property
    exact ⟨⟨(a.val,_),nz,inf_le_right⟩,⟨l.trans inf_le_left,inf_le_left⟩,inf_le_left⟩


variable (i : CompleteLatticeHom A (ProductBA f g)) (k : CompleteLatticeHom W (ProductBA f g))
    (hi : ∀ p : ProductOrder f g, project i (cone p) = (leftCoord f g p).val)
    (hk : ∀ p : ProductOrder f g, project k (cone p) = p.val.2)


theorem foot_left (t : ProductOrder f g) : t.val.2 ≤ foot f g (leftCoord f g t).val := by
  change t.val.2 ≤ g (project f (t.val.1 ⊓ f (project g t.val.2)))
  rw [show project f (t.val.1 ⊓ f (project g t.val.2)) =
    project f t.val.1 ⊓ project g t.val.2 from
    proj_cut f.toBoundedLatticeHom _ (proj_gc f) _ _,map_inf]
  exact le_inf t.property.2 (le_map_project g _)

include hi hk in
theorem tile_rectangle (p : ProductOrder f g) : i p.val.1 ⊓ k p.val.2 = cone p := by
  apply le_antisymm
  · apply (cone_span _).2
    rintro _ ⟨h,q,rfl⟩
    have l := (project_le i).mpr (h.trans inf_le_left)
    have r := (project_le k).mpr (h.trans inf_le_right)
    rw [hi] at l
    rw [hk] at r
    apply cone_le_of_dense
    intro t le
    have good := foot_left f g t
    have lt : (leftCoord f g t).val ≤ (leftCoord f g q).val :=
      inf_le_inf le.1 (OrderHomClass.mono f ((proj_gc g).monotone_l le.2))
    exact ⟨⟨((leftCoord f g t).val,t.val.2),t.property.1,good⟩,⟨inf_le_left,le_rfl⟩,
      cone_mono ⟨lt.trans l,le.2.trans r⟩⟩
  rw [le_inf_iff,← project_le,← project_le,hi,hk]
  exact ⟨inf_le_left,le_rfl⟩

include hi hk in
theorem left_correct (a : A) : project k (i a) = foot f g a := by
  apply le_antisymm
  · apply (project_le k).mpr
    apply (cone_span _).2
    rintro _ ⟨h,p,rfl⟩
    have l := (project_le i).mpr h
    rw [hi] at l
    rw [← project_le,hk]
    exact (foot_left f g p).trans (OrderHomClass.mono g ((proj_gc f).monotone_l l))
  by_cases h : foot f g a = ⊥
  · rw [h]; exact bot_le
  let p : ProductOrder f g := ⟨(a,foot f g a),h,le_rfl⟩
  have le : cone p ≤ i a := by
    rw [← project_le,hi]
    exact inf_le_left
  exact (hk p).ge.trans ((proj_gc k).monotone_l le)

include fi hi hk in
theorem commutes (u : M) : i (f u) = k (g u) := by
  apply le_antisymm
  · rw [← project_le,left_correct f g i k hi hk,foot,project_map f fi]
  apply (cone_span _).2
  rintro _ ⟨h,p,rfl⟩
  have l := (project_le k).mpr h
  rw [hk] at l
  rw [← project_le,hi]
  exact inf_le_right.trans (OrderHomClass.mono f ((project_le g).mpr l))


include fi hi hk in
theorem right_correct (t : W) : project i (k t) = f (project g t) := by
  apply le_antisymm
  · apply (project_le i).mpr
    apply (cone_span _).2
    rintro _ ⟨h,p,rfl⟩
    have l := (project_le k).mpr h
    rw [hk] at l
    rw [← project_le,hi]
    exact inf_le_right.trans (OrderHomClass.mono f ((proj_gc g).monotone_l l))
  by_cases h : f (project g t) = ⊥
  · rw [h]; exact bot_le
  have nz : t ≠ ⊥ := fun e => h (by rw [e,(proj_gc g).l_bot,map_bot])
  have top : t ≤ foot f g ⊤ := by
    rw [foot,← map_top f,project_map f fi,map_top]
    exact le_top
  let p : ProductOrder f g := ⟨(⊤,t),nz,top⟩
  have le : cone p ≤ k t := by rw [← project_le,hk]
  have eq : project i (cone p) = f (project g t) := by
    rw [hi]
    exact top_inf_eq _
  exact eq.ge.trans ((proj_gc i).monotone_l le)

include hi hk in
theorem dense_tiles (b : ProductBA f g) (nz : b ≠ ⊥) :
    ∃ a t, i a ⊓ k t ≠ ⊥ ∧ i a ⊓ k t ≤ b := by
  obtain ⟨_,⟨p,rfl⟩,le⟩ := cone_dense.2 b nz
  exact ⟨p.val.1,p.val.2,by rw [tile_rectangle f g i k hi hk p]; exact cone_pos _,
    (tile_rectangle f g i k hi hk p).le.trans le⟩

include hk in
theorem realizes_right (t : W) : k t = right (foot f g) t := by
  apply le_antisymm
  · apply (cone_span _).2
    rintro _ ⟨h,p,rfl⟩
    exact below_right _ p ((hk p).ge.trans ((project_le k).mpr h))
  exact iSup_le fun p => iSup_le fun le => (project_le k).mp ((hk p).le.trans le)

end Relative

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
