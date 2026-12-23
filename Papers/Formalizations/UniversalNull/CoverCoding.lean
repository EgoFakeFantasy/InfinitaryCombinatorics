import Formalizations.UniversalNull.WideCover
import Formalizations.UniversalNull.SetForcing

/-! Pass the obstruction through the isomorphism of completions.
Use a ground set of size κ and the very same coded forcing. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Ω : Type u} [LinearOrder Ω]
variable {p q : Prep s Ω} {v : p.Q} {B : Completion (Joint s Ω)}

universe v
variable {M : Type*} {N : Type v} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]

theorem ExcludesCover.rename (h : ExcludesCover M I) (e : M ≃o N) :
    ExcludesCover N I := by
  intro Y b m k
  have a := h (fun i => (Y i).rename e.symm) (e.symm b)
    (fun i => RealFamily.rename_cut e.symm (m i)) (by
      intro y
      rw [← RealFamily.rename_union]
      exact e.symm.monotone (k (e ∘ y)))
  apply e.symm.injective
  rw [a,BotHomClass.map_bot]

abbrev CoverIndex := (2 ^ smallBound fairLaw : Cardinal.{0}).out

theorem cover_size : #CoverIndex = 2 ^ smallBound fairLaw := Cardinal.mk_out _

instance cover_nonempty : Nonempty CoverIndex :=
  Cardinal.mk_ne_zero_iff.mp (by
    rw [cover_size]
    exact (aleph0_pos.trans_le (aleph0_le_continuum.trans (small_wide fairLaw).big)).ne')

theorem cover_excluded : ExcludesCover SetAlgebra CoverIndex :=
  ((small_wide fairLaw).excludes_cover (small_enough fairLaw)
    cover_size.le).rename (codedCompletion fairLaw SetOrder)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
