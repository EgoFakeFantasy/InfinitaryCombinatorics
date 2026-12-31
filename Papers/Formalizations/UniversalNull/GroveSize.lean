import Formalizations.UniversalNull.SizeBounds
import Formalizations.UniversalNull.GroveProbability

/-! The grid readings separate Boolean values. This gives the size
bound even when the whole space of input assignments is very large. -/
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

open Cardinal

include hi

theorem size_tuple (p : Over f) (t : Charged T) (ht : #T ≤ 𝔠)
    (I : Type) [Fintype I] : #(TupleBA f I) ≤ 𝔠 := by
  have r := t.restrict f hi
  have hr := (mk_le_of_injective hi).trans ht
  let j (x : FibreRow R T I) : R × (I → T) :=
    (x.root, fun i => (stoneIso T).symm (x.slot i))
  have ij : Function.Injective j := by
    rintro ⟨r,u⟩ ⟨s,v⟩ h
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    have : u = v := funext fun i => (stoneIso T).symm.injective (congrFun e i)
    rw [this]
  obtain ⟨w⟩ := tuple_probability f hi p I
  apply (r.extend w).size (FibreRow.val (I := I) f)
    ((mk_le_of_injective ij).trans (size_prod hr (size_countable ht)))
  intro v n
  obtain ⟨U,h,⟨x,hx⟩,rfl⟩ := region_dense v n
  obtain ⟨q,k,l⟩ := h x hx
  exact ⟨q,(region_ne _).mpr ⟨_,k⟩,region_mono _ _ l⟩

theorem size_grove (p : Over f) (t : Charged T) (ht : #T ≤ 𝔠) :
    #(GroveBA f) ≤ 𝔠 := by
  obtain ⟨θ,_,sep⟩ := paint_states f
  let g (x : GroveBA f) := fun k => θ k x
  have reflects {x y} (h : g x = g y) : x ≤ y := by
    rw [← disjoint_compl_right_iff,disjoint_iff]
    by_contra ne
    obtain ⟨k,hk⟩ := sep _ ne
    apply hk
    rw [InfHomClass.map_inf,show θ k x = θ k y from congrFun h k,← InfHomClass.map_inf,inf_compl_eq_bot,BotHomClass.map_bot]
  have inj : Function.Injective g :=
    fun _ _ h => le_antisymm (reflects h) (reflects h.symm)
  exact (mk_le_of_injective inj).trans (size_pi (fun k => size_tuple f hi p t ht (Board k)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
