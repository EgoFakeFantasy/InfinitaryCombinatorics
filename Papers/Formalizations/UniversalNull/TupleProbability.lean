import Formalizations.UniversalNull.GroveFrame
import Formalizations.UniversalNull.PathQuotients

/-! Strict quotient names over the prefix for finite relative powers.
Use disjoint sums of positions and the existing relative-product state. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)
variable (hi : Function.Injective f)


section
variable {A B : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]

def Over.equiv (e : A ≃o B) : Over (asComplete e) := by
  let h := (asComplete e.symm).toBoundedLatticeHom
  have eq : project (asComplete e) = ⇑h := by
    funext x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact (project_map (asComplete e) e.injective y).trans (e.symm_apply_apply y).symm
  exact ⟨_,eq.symm ▸ boolean_state_strict h⟩

theorem Over.of_bijective (i : CompleteLatticeHom A B) (bij : Function.Bijective i) :
    Nonempty (Over i) := by
  let j : A ↪o B := ⟨⟨i,bij.1⟩,by
    intro a b
    change i a ≤ i b ↔ a ≤ b
    rw [← inf_eq_left,← InfHomClass.map_inf,bij.1.eq_iff,inf_eq_left]⟩
  exact ⟨Over.equiv (OrderIso.ofSurjective j bij.2)⟩
end

variable {I J : Type} [Fintype I] [Fintype J]

include hi in
theorem tuple_equiv (e : I ≃ J) : Nonempty (Over (tupleMap f e.toEmbedding)) := by
  refine Over.of_bijective _ ⟨tupleMap_inj f hi _,fun v => ⟨tupleMap f e.symm.toEmbedding v,?_⟩⟩
  have h : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl J := by
    apply Function.Embedding.ext
    exact e.apply_symm_apply
  rw [← CompleteLatticeHom.comp_apply,← tupleMap_comp,h,tupleMap_self]

include hi in
theorem tuple_empty [IsEmpty I] : Nonempty (Over (tupleBase f I)) := by
  refine Over.of_bijective _ ⟨tupleBase_inj f hi I,?_⟩
  intro x
  obtain ⟨U,h,rfl⟩ := region_rep x
  let d := FibrePoint.down f I
  have inj : Function.Injective d.map := fun z w e =>
    FibrePoint.raw_inj f (Prod.ext e (funext fun i => isEmptyElim i))
  refine ⟨(catStone R).symm (region (d.op U h)),?_⟩
  change d.up (catStone R ((catStone R).symm _)) = _
  rw [OrderIso.apply_symm_apply,OpenArrow.up_open]
  exact region_eq _ _ (preimage_image_eq U inj)

theorem tuple_unit (p : Over f) : Nonempty (Over (tupleBase f Unit)) := by
  have eq : (asComplete (tupleSingle f)).comp f = tupleBase f Unit :=
    CompleteLatticeHom.ext (tupleSingle_over f)
  rw [← eq]
  exact ⟨p.follow (Over.equiv _)⟩

include hi in
theorem tuple_add (I : Type) [Fintype I] (p : Over (tupleBase f J)) :
    Nonempty (Over (tupleMap f (inLeft I J))) := by
  obtain ⟨c⟩ := columns _ _ (tupleBase_inj f hi J) (tupleBase_inj f hi I)
  obtain ⟨e,_,r⟩ := tuple_product f c
  obtain ⟨q,hq,_⟩ := c.toRight p.property
  have k : (asComplete e).comp c.right = tupleMap f (inLeft I J) := CompleteLatticeHom.ext r
  rw [← k]
  exact ⟨Over.follow (f := c.right) ⟨q,hq⟩ (Over.equiv e)⟩

include hi in
theorem tuple_change (e : I ≃ J) (p : Over (tupleBase f I)) :
    Nonempty (Over (tupleBase f J)) := by
  obtain ⟨v⟩ := tuple_equiv f hi e
  have h : (tupleMap f e.toEmbedding).comp (tupleBase f I) = tupleBase f J :=
    CompleteLatticeHom.ext (tupleMap_base f _)
  rw [← h]
  exact ⟨p.follow v⟩

include hi in
theorem tuple_probability (p : Over f) (I : Type) [Fintype I] :
    Nonempty (Over (tupleBase f I)) := by
  refine Fintype.induction_empty_option
    (P := fun K => Nonempty (Over (tupleBase f K))) ?_ (tuple_empty f hi) ?_ I
  · intro K L _ e h
    letI := Fintype.ofEquiv L e.symm
    exact h.elim (tuple_change f hi e)
  intro K _ h
  obtain ⟨u⟩ := h
  obtain ⟨v⟩ := tuple_unit f p
  obtain ⟨w⟩ := tuple_add f hi K v
  have eq : (tupleMap f (inLeft K Unit)).comp (tupleBase f K) = tupleBase f (K ⊕ Unit) :=
    CompleteLatticeHom.ext (tupleMap_base f _)
  have q : Nonempty (Over (tupleBase f (K ⊕ Unit))) := by
    rw [← eq]
    exact ⟨u.follow w⟩
  let e : K ⊕ Unit ≃ Option K :=
    (Equiv.sumCongr (Equiv.refl K) (Equiv.equivPUnit Unit)).trans
      (Equiv.optionEquivSumPUnit.{0,0} K).symm
  exact q.elim (tuple_change f hi e)



include hi in
theorem tuple_increment (p : Over f) (d : I ↪ J) : Nonempty (Over (tupleMap f d)) := by
  classical
  let S := range d
  let e := ((Equiv.ofInjective d d.injective).sumCongr (Equiv.refl ↥Sᶜ)).trans
    (Equiv.Set.sumCompl S)
  have eq : (inLeft I ↥Sᶜ).trans e.toEmbedding = d := by
    apply Function.Embedding.ext; intro i; rfl
  obtain ⟨v⟩ := tuple_probability f hi p ↥Sᶜ
  obtain ⟨w⟩ := tuple_add f hi I v
  obtain ⟨u⟩ := tuple_equiv f hi e
  have h := tupleMap_comp f (inLeft I ↥Sᶜ) e.toEmbedding
  rw [eq] at h
  rw [h]
  exact ⟨w.follow u⟩

theorem grove_ground_prob (p : Over f) (F : Type) [Fintype F] :
    Nonempty (Over (groveCol f hi F).left) := by
  obtain ⟨v⟩ := tuple_probability f hi p F
  obtain ⟨q,h,_⟩ := (groveCol f hi F).toLeft (Grove.base_inj f hi) v.property
  exact ⟨⟨q,h⟩⟩

theorem grove_position_prob (p : Over f) (d : I ↪ J) :
    Nonempty (Over (grovePos f hi d)) := by
  obtain ⟨v⟩ := tuple_increment f hi p d
  obtain ⟨q,_⟩ := carryR_strict (groveCol f hi I) (groveCol f hi J) _ (tupleMap_inj f hi d)
    (tupleMap_base f d) (Grove.base_inj f hi) v
  exact ⟨q⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
