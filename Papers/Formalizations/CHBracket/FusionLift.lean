import Formalizations.CHBracket.FusionAbsolute

/-!
# Fusion on the two lifted filtrations, for sequences in the ground
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}

namespace Lifted
variable (T : Lifted S κ w)

theorem counted₁ (h : T.ground.Counted w) : T.first.Counted w := by
  have u := (T.j₁.countedRows T.W.K T.nat T.B T.R T.L T.closed
    (by rw [T.small_nat]; exact T.closure₁)).mp h
  rwa [T.small_nat] at u

theorem counted₂ (h : T.ground.Counted w) : T.second.Counted w := by
  have u := (T.j₂.countedRows T.W.K T.nat T.B T.R T.L T.closed
    (by rw [T.small_nat₂]; exact T.closure₂)).mp h
  rwa [T.small_nat₂] at u

namespace GradedHistory
variable {T : Lifted S κ w} (g : GradedHistory T)

theorem fusion₁ (h : g.source.Fusion) : g.first.Fusion := by
  have u := (T.j₁.fusionRows T.W.K T.nat T.B T.R T.L g.E g.N T.closed
    (by rw [T.small_nat]; exact T.closure₁)).mp h
  rw [T.small_nat] at u
  exact u

theorem fusion₂ (h : g.source.Fusion) : g.second.Fusion := by
  have u := (T.j₂.fusionRows T.W.K T.nat T.B T.R T.L g.E g.N T.closed
    (by rw [T.small_nat₂]; exact T.closure₂)).mp h
  rw [T.small_nat₂] at u
  exact u

end GradedHistory
end Lifted
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
