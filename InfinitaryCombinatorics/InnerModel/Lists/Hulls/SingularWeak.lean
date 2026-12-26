import InfinitaryCombinatorics.InnerModel.Lists.Hulls.PrunedSquare
import InfinitaryCombinatorics.InnerModel.Lists.CoreWeak

/-! # Dodd–Jensen weak square at every singular cardinal

This is the ambient sentence already used in the transfer library. No
internal square principle is assumed. The construction takes place in
the ambient universe, so no claim about membership of the graph in K is needed.
直接证明既有的外部弱平方闭句。构造在宇宙中进行，不要求所造的图属于 K。
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P L g n o m : M.Domain}
variable {G' H' F' R' X' N' U' T' L' c' f h u v : M.Domain}

variable {S O Z' Q R₀ i' J : M.Domain}

variable {ν : M.Domain}

theoremₛ singular_weak_from_charts (charts : SuccessorChartsLaw k) : SingularWeakLaw Z := by
  rintro χ μ ⟨cc,sing⟩ next
  haveₛ⟨w,hw⟩ := ZF.exists_omega Z
  haveₛ⟨wc,Γ,Q,board⟩ := singular_board C charts hw cc sing next
  have inf : M.IsInfiniteCardinal I w χ :=
    ⟨cc,ZF.exists_inclusionInjection Z I (cc.1.transitive _ wc)⟩
  exact board.weak C hw wc inf (ZFC.hartogs_regular_l I C hw inf next)

theoremₛ singularWeakSquares_derives : Derives noMeasurableTheory singularWeakSquares := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨c,_⟩ := models_iff.mp h
  let z := ZFC.models_zf_l c
  exact (singularWeakSquares_iff z).mpr (singular_weak_from_charts c
    ((successorCharts_iff z).mp (FirstOrderSemantics.sound_l h successorCharts_derives)))

theoremₛ singularWeakSquares_lower_bound :
    Derives ZFC (implication (negated singularWeakSquares) innerMeasurable) :=
  lowerBound singularWeakSquares_derives

end InfinitaryCombinatorics.DoddJensen.Guessing
