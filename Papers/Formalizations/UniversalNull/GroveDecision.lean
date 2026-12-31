import Formalizations.UniversalNull.GroveSeparation
import Formalizations.UniversalNull.ForestReal
import Formalizations.UniversalNull.GroveLocal

/-! Residual decision in the total space. A residual fact in one
fibre is used to find a point in each open set. Compact keys then
give actual open neighbourhoods of decisions in the total space. -/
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

open Birth

theorem grove_decides_key (t : Label (Point T)) (k : ℕ) :
    ∀ᶠ x in residual (Grove f), ∀ y : Input, y.1 = k →
      seen x.tree y t ∨ seen x.tree y ⟨t.valᶜ,t.property.compl⟩ := by
  let b : Label (Point T) := ⟨t.valᶜ,t.property.compl⟩
  let D := {x : Grove f | ∀ y : Input, y.1 = k → seen x.tree y t ∨ seen x.tree y b}
  apply mem_of_superset (residual_of_dense_open (isOpen_interior (s := D)) ?_) interior_subset
  rw [dense_iff_inter_open]
  rintro U hU ⟨z,hz⟩
  let t' : Bool → Label (Point T) := fun i => if i then t else b
  obtain ⟨x,hx,_,e⟩ := fibre_decides f t' hU z hz
  have dec (y) : seen x.tree y t ∨ seen x.tree y b :=
    (Classical.em (x.tree.val y ∈ t.val)).imp (e true y).mpr (e false y).mpr
  have cp := (isCompact_singleton (x := k)).prod (isCompact_univ (X := Bits))
  obtain ⟨u,hu,s⟩ := local_decisions cp dec
  have neg : (⟨b.valᶜ,b.property.compl⟩ : Label (Point T)) = t :=
    Subtype.ext (compl_compl _)
  obtain ⟨v,hv,r⟩ := local_decisions (w := x.tree) (t := b) cp (fun y => by
    rw [neg]; exact (dec y).symm)
  refine ⟨x,hx,interior_maximal ?_
    ((u.property.inter v.property).preimage Grove.tree_cont) ⟨hu,hv⟩⟩
  intro w hw y hy
  exact (dec y).imp (s _ hw.1 y ⟨hy,mem_univ _⟩).mpr (r _ hw.2 y ⟨hy,mem_univ _⟩).mpr

theorem grove_decides (t : Label (Point T)) :
    ∀ᶠ x in residual (Grove f), ∀ y, seen x.tree y t ↔ x.tree.val y ∈ t.val := by
  filter_upwards [eventually_countable_forall.mpr (grove_decides_key f t)] with x h y
  refine ⟨?_,fun m => ?_⟩
  · rintro ⟨_,a,b⟩; exact b y a
  rcases h y.1 y rfl with yes|⟨_,a,b⟩
  · exact yes
  exact (b y a m).elim

variable (x : ℕ → T)

theorem grove_real_decided :
    ∀ᶠ w in residual (Grove f), ∀ y n, forestReal x w.tree y n = true ↔ w.tree.val y (x n) := by
  filter_upwards [eventually_countable_forall.mpr
    (fun n => grove_decides f (stoneIso T (x n)))] with w hw
  exact fun y n => (forestReal_bit x w.tree y n).trans (hw n y)

theorem grove_real_continuous :
    ∀ᶠ w in residual (Grove f), Continuous (forestReal x w.tree) := by
  filter_upwards [grove_real_decided f x,eventually_countable_forall.mpr
    (fun n => grove_decides f (stoneIso T (x n)ᶜ))] with w hw hc
  refine continuous_pi fun n => continuous_iff_continuousAt.mpr fun y => ?_
  apply (tendsto_const_nhds (x := forestReal x w.tree y n)).congr'
  by_cases h : w.tree.val y (x n)
  · obtain ⟨c,hy,m⟩ := (forestReal_bit x w.tree y n).mp ((hw y n).mpr h)
    filter_upwards [(cyl_open c).mem_nhds hy] with z hz
    exact ((hw y n).mpr h).trans ((hw z n).mpr (m z hz)).symm
  have comp : w.tree.val y ((x n)ᶜ) := by rw [map_compl']; exact h
  obtain ⟨c,hy,m⟩ := (hc n y).mpr comp
  filter_upwards [(cyl_open c).mem_nhds hy] with z hz
  have notz : ¬ w.tree.val z (x n) := by
    have a : w.tree.val z ((x n)ᶜ) := m z hz
    rwa [map_compl'] at a
  exact (Bool.eq_false_iff.mpr (mt (hw y n).mp h)).trans
    (Bool.eq_false_iff.mpr (mt (hw z n).mp notz)).symm


include f in
theorem grove_real_injective (hi : Function.Injective f) (c : Columns f f)
    (diff : equalReal x c.left c.right = ⊥) :
    ∀ᶠ w in residual (Grove f), Function.Injective (forestReal x w.tree) := by
  filter_upwards [grove_real_decided f x,grove_separate f hi x c diff] with w hw h y z e
  by_contra ne
  obtain ⟨n,d⟩ := h y z ne
  apply d
  rw [← hw,← hw,e]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
