import Formalizations.UniversalNull.ProductAction

/-! Carry a map on the right of a relative product. The first coordinate
of a normalized tile remains unchanged, but its left projection already
includes the right mask. -/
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
    (c : Columns g f) (d : Columns g k)
    (i : CompleteLatticeHom M N) (hi : Function.Injective i) (e : ∀ t, i (f t) = k t)


def trimTile (g : CompleteLatticeHom R W) (i : CompleteLatticeHom M N)
    (e : ∀ t, i (f t) = k t) (p : ProductOrder g k) : ProductOrder g f :=
  ⟨(p.val.1,project i p.val.2),by
    intro n
    exact p.property.1 (bot_unique (((project_le i).mp n.le).trans_eq (BotHomClass.map_bot i))),by
    change project i p.val.2 ≤ f (project g p.val.1)
    rw [project_le,e]
    exact p.property.2⟩

include hi in
theorem trim_projection (g : CompleteLatticeHom R W) : IsProjection (trimTile g i e) where
  mono _ _ h := ⟨h.1,(Relative.proj_gc i).monotone_l h.2⟩
  dense p := by
    have n : i p.val.2 ≠ ⊥ := fun z => p.property.1 (hi (z.trans (BotHomClass.map_bot _).symm))
    have a : i p.val.2 ≤ foot g k p.val.1 :=
      (OrderHomClass.mono i p.property.2).trans_eq (e _)
    exact ⟨⟨(p.val.1,i p.val.2),n,a⟩,le_rfl,(project_map i hi p.val.2).le⟩
  lift q p h := by
    have l : p.val.2 ≤ project i q.val.2 := h.2
    have eq : project i (q.val.2 ⊓ i p.val.2) = p.val.2 :=
      (proj_cut i.toBoundedLatticeHom _ (Relative.proj_gc i) _ _).trans (inf_eq_right.mpr l)
    have n : q.val.2 ⊓ i p.val.2 ≠ ⊥ := by
      intro no
      rw [no,(Relative.proj_gc i).l_bot] at eq
      exact p.property.1 eq.symm
    have a : q.val.2 ⊓ i p.val.2 ≤ foot g k p.val.1 :=
      inf_le_right.trans ((OrderHomClass.mono i p.property.2).trans_eq (e _))
    exact ⟨⟨(_,q.val.2 ⊓ i p.val.2),n,a⟩,⟨h.1,inf_le_left⟩,le_rfl,eq.le⟩

def carryR (_c : Columns g f) (_d : Columns g k) (i : CompleteLatticeHom M N)
    (hi : Function.Injective i) (e : ∀ t, i (f t) = k t) :
    CompleteLatticeHom (ProductBA g f) (ProductBA g k) :=
  (trim_projection i hi e g).embed

theorem carryR_inj : Function.Injective (carryR c d i hi e) :=
  (trim_projection i hi e g).injective

theorem carryR_left (w : W) : carryR c d i hi e (c.left w) = d.left w := by
  apply completion_ext
  intro p
  rw [carryR,(trim_projection i hi e g).cone_embed,← project_le,← project_le,c.projL,d.projL]
  change p.val.1 ⊓ foot f g (project i p.val.2) ≤ w ↔ p.val.1 ⊓ foot k g p.val.2 ≤ w
  rw [tile_foot i e]

theorem carryR_right (t : M) : carryR c d i hi e (c.right t) = d.right (i t) := by
  apply completion_ext
  intro p
  rw [carryR,(trim_projection i hi e g).cone_embed,← project_le,← project_le,c.projR,d.projR]
  exact project_le i

theorem carryR_project (gi : Function.Injective g) (x : N) :
    project (carryR c d i hi e) (d.right x) = c.right (project i x) := by
  by_cases h : x = ⊥
  · rw [h,BotHomClass.map_bot,(Relative.proj_gc _).l_bot,(Relative.proj_gc _).l_bot,
      BotHomClass.map_bot]
  have a : foot g k ⊤ = ⊤ := by rw [foot,← TopHomClass.map_top g,project_map g gi,TopHomClass.map_top]
  let p : ProductOrder g k := ⟨(⊤,x),h,le_top.trans_eq a.symm⟩
  have z : d.right x = cone p := by
    rw [← tile_rectangle g k d.left d.right d.projL d.projR]
    change _ = d.left ⊤ ⊓ d.right x
    rw [TopHomClass.map_top,top_inf_eq]
  rw [z,carryR,(trim_projection i hi e g).project_cone,
    ← tile_rectangle g f c.left c.right c.projL c.projR]
  change c.left ⊤ ⊓ c.right (project i x) = _
  rw [TopHomClass.map_top,top_inf_eq]

theorem carryR_strict (gi : Function.Injective g) (p : Over i) :
    ∃ q : Over (carryR c d i hi e), Coherent d.right c.right p.val q.val := by
  have dense (z : ProductBA g k) (nz : z ≠ ⊥) :
      ∃ t v, d.right t ⊓ carryR c d i hi e v ≠ ⊥ ∧ d.right t ⊓ carryR c d i hi e v ≤ z := by
    obtain ⟨w,t,n,l⟩ := d.dense z nz
    refine ⟨t,c.left w,?_,?_⟩ <;> rw [carryR_left,inf_comm] <;> assumption
  obtain ⟨q,hq,old,_⟩ := strict_square i.toBoundedLatticeHom c.right.toBoundedLatticeHom
    d.right.toBoundedLatticeHom (carryR c d i hi e).toBoundedLatticeHom _ _ _
    (Relative.proj_gc i) (Relative.proj_gc c.right) (Relative.proj_gc _)
    (carryR_project c d i hi e gi) dense p.val p.property
  exact ⟨⟨q,hq⟩,old⟩

theorem carryR_action {α : Dynamics W} (L : ProductAction c α) (H : ProductAction d α)
    (m : Move) (x : ProductBA g f) :
    H.act.map m (carryR c d i hi e x) = carryR c d i hi e (L.act.map m x) := by
  have comm : (asComplete (H.act.map m)).comp (carryR c d i hi e) =
      (carryR c d i hi e).comp (asComplete (L.act.map m)) := by
    apply rectangle_ext c
    · intro w
      simp only [CompleteLatticeHom.comp_apply,asComplete_apply,carryR_left,L.left,H.left]
    intro t
    simp only [CompleteLatticeHom.comp_apply,asComplete_apply,carryR_right,L.right,H.right]
  exact DFunLike.congr_fun comm x


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
