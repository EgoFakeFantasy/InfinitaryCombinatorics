import Formalizations.UniversalNull.ProductReading
import Formalizations.UniversalNull.SamplerData

/-! A map over the common algebra induces a complete map on the actual
relative products. Projecting just the first coordinate gives a projection
of the normalized forcing orders. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open Relative
open scoped InfinitaryCombinatorics.Forcing
variable {R W M N : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
    [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
    {f : CompleteLatticeHom R M} {k : CompleteLatticeHom R N} {g : CompleteLatticeHom R W}
    (c : Columns f g) (d : Columns k g)
    (i : CompleteLatticeHom M N) (hi : Function.Injective i) (e : ∀ t, i (f t) = k t)

include e in
theorem tile_foot (g : CompleteLatticeHom R W) (z : N) :
    foot f g (project i z) = foot k g z := by
  have h : i.comp f = k := CompleteLatticeHom.ext e
  rw [foot,← project_comp,h]

def reduceTile (g : CompleteLatticeHom R W) (i : CompleteLatticeHom M N)
    (e : ∀ t, i (f t) = k t) (p : ProductOrder k g) : ProductOrder f g :=
  ⟨(project i p.val.1,p.val.2),p.property.1,by
    change p.val.2 ≤ foot f g (project i p.val.1)
    rw [tile_foot i e]
    exact p.property.2⟩

include hi in
theorem reduce_projection (g : CompleteLatticeHom R W) : IsProjection (reduceTile g i e) where
  mono := fun _ _ h => ⟨(Relative.proj_gc i).monotone_l h.1,h.2⟩
  dense p := by
    have h := tile_foot i e g (i p.val.1)
    rw [project_map i hi] at h
    exact ⟨⟨(i p.val.1,p.val.2),p.property.1,p.property.2.trans_eq h⟩,
      (project_map i hi p.val.1).le,le_rfl⟩
  lift q p h := by
    have l : p.val.1 ≤ project i q.val.1 := h.1
    have eq : project i (q.val.1 ⊓ i p.val.1) = p.val.1 :=
      (proj_cut i.toBoundedLatticeHom _ (Relative.proj_gc i) _ _).trans (inf_eq_right.mpr l)
    have he := tile_foot i e g (q.val.1 ⊓ i p.val.1)
    rw [eq] at he
    exact ⟨⟨(_,p.val.2),p.property.1,p.property.2.trans_eq he⟩,⟨inf_le_left,h.2⟩,eq.le,le_rfl⟩

def carry (_c : Columns f g) (_d : Columns k g) (i : CompleteLatticeHom M N)
    (hi : Function.Injective i) (e : ∀ t, i (f t) = k t) :
    CompleteLatticeHom (ProductBA f g) (ProductBA k g) :=
  (reduce_projection i hi e g).embed

theorem carry_inj : Function.Injective (carry c d i hi e) :=
  (reduce_projection i hi e g).injective

theorem carry_left (x : M) : carry c d i hi e (c.left x) = d.left (i x) := by
  apply completion_ext
  intro p
  rw [carry,(reduce_projection i hi e g).cone_embed,← project_le,← project_le,c.projL,d.projL]
  change project i p.val.1 ⊓ f (project g p.val.2) ≤ x ↔
    p.val.1 ⊓ k (project g p.val.2) ≤ i x
  have eq : project i (p.val.1 ⊓ i (f (project g p.val.2))) =
      project i p.val.1 ⊓ f (project g p.val.2) :=
    proj_cut i.toBoundedLatticeHom _ (Relative.proj_gc i) _ _
  rw [← eq,project_le,e]

theorem carry_right (w : W) : carry c d i hi e (c.right w) = d.right w := by
  apply completion_ext
  intro p
  rw [carry,(reduce_projection i hi e g).cone_embed,← project_le,← project_le,c.projR,d.projR]
  rfl

theorem carry_project (x : N) : project (carry c d i hi e) (d.left x) = c.left (project i x) := by
  by_cases h : foot k g x = ⊥
  · have z : x = ⊥ := d.injL (by
      rw [BotHomClass.map_bot]
      have le := le_map_project d.right (d.left x)
      rw [left_correct k g d.left d.right d.projL d.projR,h,BotHomClass.map_bot] at le
      exact bot_unique le)
    rw [z,BotHomClass.map_bot,(Relative.proj_gc _).l_bot,(Relative.proj_gc i).l_bot,
      BotHomClass.map_bot]
  let p : ProductOrder k g := ⟨(x,foot k g x),h,le_rfl⟩
  have le : d.left x ≤ d.right (foot k g x) :=
    (project_le d.right).mp (left_correct k g d.left d.right d.projL d.projR x).le
  have z : d.left x = cone p :=
    (inf_eq_left.mpr le).symm.trans (tile_rectangle k g d.left d.right d.projL d.projR p)
  rw [z,carry,(reduce_projection i hi e g).project_cone,
    ← tile_rectangle f g c.left c.right c.projL c.projR]
  change c.left (project i x) ⊓ c.right (foot k g x) = c.left (project i x)
  rw [inf_eq_left,← project_le,left_correct f g c.left c.right c.projL c.projR,tile_foot i e]

theorem carry_dense (z : ProductBA k g) (nz : z ≠ ⊥) :
    ∃ t v, d.left t ⊓ carry c d i hi e v ≠ ⊥ ∧ d.left t ⊓ carry c d i hi e v ≤ z := by
  obtain ⟨t,w,p,l⟩ := d.dense z nz
  exact ⟨t,c.right w,by rw [carry_right]; exact p,by rw [carry_right]; exact l⟩

theorem carry_strict (p : Over i) :
    ∃ q : Over (carry c d i hi e), Coherent d.left c.left p.val q.val := by
  obtain ⟨q,hq,old,_⟩ := strict_square i.toBoundedLatticeHom c.left.toBoundedLatticeHom
    d.left.toBoundedLatticeHom (carry c d i hi e).toBoundedLatticeHom _ _ _
    (Relative.proj_gc i) (Relative.proj_gc c.left) (Relative.proj_gc _)
    (carry_project c d i hi e) (carry_dense c d i hi e) p.val p.property
  exact ⟨⟨q,hq⟩,old⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
