import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Frame
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Obstruction

/-! # Consecutive grades giving a short club with registered initial segments

The input moves only through the higher operation. At the least
successful length all smaller windows are bounded, uniformly on one
critical tail. No extra assumptions about the collapsed levels enter
the statement.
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

variable {U₀ X₀ P g : M.Domain}
variable {L n m J R' Q A' H₀ : M.Domain}

variable (site : WindowSite k w χ μ β s P X)
  (pair : AdjacentGrades k w P μ X A L n m G H F)
include site

include pair
theoremₛ WindowSite.short (sb : M.MemberSubset s β)
    (board : TraceBoard I χ μ P s A' Q)
    (ux : M.MemberSubset U₀ X₀) (it : Dj_iterate_d k d X₀ U₀ μ μ T V)
    (step : Ja_step_d P X T) (bd : M.MemberSubset β d)
    (start : UniformFill (M := M) X G F s μ β χ)
    (small : ∀ i, (∀ z, ¬ M.mem z i) → ¬ UniformFill (M := M) X G F s μ β i) :
    ∃ Y, ShortClub I χ β Y ∧ ListTraces I Q β Y := by
  haveₛ⟨_,_,_,Y,anchors,data,stable,oi,ic,short,read⟩ :=
    (pair.frame C site step).minimal C site sb ux it step bd start small
  exact ⟨Y,short,site.traces C pair anchors data stable board oi ic short.1 read⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
