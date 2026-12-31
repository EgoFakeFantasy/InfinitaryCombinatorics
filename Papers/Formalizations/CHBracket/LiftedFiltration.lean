import Formalizations.CHBracket.OrdinalGlue
import Formalizations.CHBracket.RelativeClosure
import Formalizations.CHBracket.RelativeTestTransfer
import Formalizations.CHBracket.OrdinalCritical

/-!
# The two images of a coded filtration

The second filtration is the direct image from the ground model under
the double ultrapower map. It is also the image of the first under
either of the two factor maps.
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

structure Lifted (S : Structure.{1}) (κ w : S.Domain) where
  W : Frame (S := S) κ
  A : Power W.single
  D : Power W.double
  hw : S.IsOmega w
  closed : OmegaClosed_d (S := S) W.U w
  B : W.X.Domain
  R : W.X.Domain
  L : W.X.Domain
  laws : Laws_d (S := S) κ B.val R.val L.val
  tall : Tall_d (S := S) w κ
  supports : Support_d (S := S) w κ B.val L.val

namespace Lifted
variable (T : Lifted S κ w)

abbrev M₀ : TransitiveModel S := ⟨T.W.zfc,T.W.U,⟨_,T.W.mem⟩,T.W.tr,T.W.theory⟩
abbrev M₁ : TransitiveModel S :=
  ⟨T.W.zfc,T.A.U,⟨_,T.A.contains⟩,T.A.tr,T.A.theory⟩
abbrev M₂ : TransitiveModel S :=
  ⟨T.W.zfc,T.D.U,⟨_,T.A.first_in_second T.D⟩,T.D.tr,T.D.theory⟩
abbrev j₁ : Embedding T.M₀ T.M₁ := ⟨T.A.j,T.A.elementary⟩
abbrev j₂ : Embedding T.M₀ T.M₂ := ⟨T.D.j,T.D.elementary⟩
abbrev left : Embedding T.M₁ T.M₂ := ⟨T.A.k T.D,T.W.left.elementary T.A T.D⟩
abbrev right : Embedding T.M₁ T.M₂ := ⟨T.A.sigma T.D,T.W.right.elementary T.A T.D⟩
abbrev κ₁ := T.A.firstImage
abbrev κ₂ := (T.D.j T.W.K).val

theorem left_j (x : T.W.X.Domain) : T.left.map (T.A.j x) = T.D.j x :=
  T.W.left.commutes T.A T.D x
theorem right_j (x : T.W.X.Domain) : T.right.map (T.A.j x) = T.D.j x :=
  T.W.right.commutes T.A T.D x

abbrev ground : Filtration S := ⟨T.W.zfc,κ,T.B.val,T.R.val,T.L.val,T.W.ord,T.laws⟩
abbrev first : Filtration S :=
  ⟨T.W.zfc,T.κ₁,(T.A.j T.B).val,(T.A.j T.R).val,(T.A.j T.L).val,
    (T.j₁.ordinal T.W.K).mp T.W.ord,(T.j₁.laws T.W.K T.B T.R T.L).mp T.laws⟩
abbrev second : Filtration S :=
  ⟨T.W.zfc,T.κ₂,(T.D.j T.B).val,(T.D.j T.R).val,(T.D.j T.L).val,
    (T.j₂.ordinal T.W.K).mp T.W.ord,(T.j₂.laws T.W.K T.B T.R T.L).mp T.laws⟩

include T in
theorem wk : S.mem w κ := uncountable T.W.zf T.W.start T.hw
theorem move : S.mem κ T.κ₁ := T.A.moves
theorem move₂ : S.mem T.κ₁ T.κ₂ := by
  have h : S.mem T.κ₁ (T.left.map (T.A.j T.W.K)).val := T.A.k_moves T.D
  rwa [T.left_j] at h

abbrev nat : T.M₀.X.Domain := ⟨w,T.W.small T.wk⟩
theorem fix₁ : T.j₁.Fixes T.W.K := fun _ h => T.A.fixes h
theorem fix₂ : T.left.Fixes (T.A.j T.W.K) := fun _ h => T.A.k_fixes T.D h
theorem fix_right : T.right.Fixes T.A.firstPoint := fun _ h => T.A.sigma_fixes T.D h
theorem small_nat : (T.j₁.map T.nat).val = w := T.A.fixes T.wk
theorem small_nat₂ : (T.j₂.map T.nat).val = w := T.A.double_fixes T.D T.wk

theorem closure₁ : OmegaClosed_d (S := S) T.A.U w :=
  (T.A.both_countably_closed T.D T.hw T.closed).1
theorem closure₂ : OmegaClosed_d (S := S) T.D.U w :=
  (T.A.both_countably_closed T.D T.hw T.closed).2

theorem height₁ : Tall_d (S := S) w T.κ₁ := by
  have u := (T.j₁.height T.nat T.W.K T.closed (by rw [T.small_nat]; exact T.closure₁)).mp T.tall
  rwa [T.small_nat] at u

theorem support₁ : Support_d (S := S) w T.κ₁ T.first.B T.first.L := by
  have u := (T.j₁.support T.nat T.W.K T.B T.L T.closed
    (by rw [T.small_nat]; exact T.closure₁)).mp T.supports
  rwa [T.small_nat] at u

theorem support₂ : Support_d (S := S) w T.κ₂ T.second.B T.second.L := by
  have u := (T.j₂.support T.nat T.W.K T.B T.L T.closed
    (by rw [T.small_nat₂]; exact T.closure₂)).mp T.supports
  rwa [T.small_nat₂] at u

end Lifted
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
