import Formalizations.UniversalNull.PairedValues
import Formalizations.UniversalNull.TableDecisions

/-! Pointwise evaluation of a conditional mass. Only the coordinates
used on the masked event need to stay in a compact set, almost surely. -/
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

open Birth
variable {F : Type} [Fintype F] {ν : Measure Input} {c : F → Cell}
    (s : Installed (Point T) ν c)

variable {I J : Type} [Fintype I] [Fintype J]

variable {Ω : Type} [MeasurableSpace Ω]

def rowMeasure (p : FibreRow R T J) (μ : Measure Ω) (H : Set Ω) (k : Ω → J → Input)
    (v : Grove f) : ℝ≥0∞ :=
  μ {y | y ∈ H ∧ v.root p.root ∧ reads v.tree (k y) p.slot}

theorem root_decision (x : Grove f) (r : R) :
    ∃ U : Set (Grove f), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, (y.root r ↔ x.root r) := by
  by_cases h : x.root r
  · exact ⟨_,(trace_open r).preimage Grove.root_cont,h,fun _ k => iff_of_true k h⟩
  exact ⟨_,(stoneLabel r).property.1.isOpen_compl.preimage Grove.root_cont,h,
    fun _ k => iff_of_false k h⟩

theorem AtCat.evaluate_row (P : Reading (readBack (catIso (Grove f))))
    (p : FibreRow R T J) (μ : Measure Ω) (H : Set Ω) (k : Ω → J → Input)
    {K : Set Input} (hK : IsCompact K) (use : ∀ᵐ y ∂μ, y ∈ H → ∀ j, k y j ∈ K)
    (x : Grove f) (h : Resolved f x p.slot) {w : Point (GroveBA f)} (atx : AtCat x w) :
    P.value (rowMeasure f p μ H k) w = rowMeasure f p μ H k x := by
  obtain ⟨U,hU,hx,d⟩ := root_decision f x p.root
  choose v m same using fun j => local_decisions hK (h j)
  have op := (isOpen_iInter_of_finite fun j => (v j).property).preimage
    (Grove.tree_cont (f := f))
  apply atx.eval
  refine ⟨_,hU.inter op,⟨hx,mem_iInter.mpr m⟩,?_⟩
  intro z hz
  apply measure_congr
  apply eventuallyEqSet_iff.mpr
  filter_upwards [use] with y hy
  refine and_congr_right fun a => and_congr (d z hz.1) ?_
  exact forall_congr' fun j => same j z.tree (mem_iInter.mp hz.2 j) _ (hy a j)

theorem row_keys (u : J → Cell) :
    ∃ K : Set Input, IsCompact K ∧ ∀ y ∈ rectangle u, ∀ j, y j ∈ K := by
  refine ⟨_,(finite_range (fun j => (u j).2.1)).isCompact.prod
    (isCompact_univ (X := ℕ → Bool)),fun y hy j => ?_⟩
  exact ⟨⟨j,(key_of_mem (hy j (mem_univ _))).symm⟩,mem_univ _⟩

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]

theorem pin_ae (t : I → Cell) :
    ∀ᵐ y ∂(pinLaw b t).prod (inputs b a J), y.1 ∈ rectangle t := by
  have h : ∀ᵐ y ∂pinLaw b t, y ∈ rectangle t :=
    mem_ae_iff.mpr ((prob_compl_eq_zero_iff (rectangle_meas _)).mpr (pin_full b t))
  exact (Measure.quasiMeasurePreserving_fst (μ := pinLaw b t) (ν := inputs b a J)).tendsto_ae.eventually h

theorem pin_keys (t : I → Cell) (d : ℕ → Cell) (u : J → Cell) :
    ∃ K : Set Input, IsCompact K ∧
      ∀ᵐ y ∂(pinLaw b t).prod (inputs b a J), y ∈ univ ×ˢ rectangle u →
        ∀ i, pinTuple I J d y i ∈ K := by
  obtain ⟨K,hK,l,r⟩ := compact_keys t d u
  refine ⟨K,hK,?_⟩
  filter_upwards [pin_ae b a t] with y hy
  rintro h (i|j)
  · exact l i (hy i (mem_univ _))
  exact r _ h.2 _

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
