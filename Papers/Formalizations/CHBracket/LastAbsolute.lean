import Formalizations.CHBracket.PrefixStage
import Formalizations.CHBracket.LastCofinal
import Formalizations.CHBracket.LastTests

/-!
# The compatibility and repetition requirements are absolute at a cut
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

variable {κ X Y A B R C Q : S.Domain}
namespace Last
open Object
variable {F H U V D W L c d a b w p q x y : S.Domain}
variable {G K T u v i j k n z : S.Domain}

variable {m : ℕ}

theorem fits_delta (K F G i V : Term m) : (fits_m K F G i V).IsDelta0 :=
  .forallMem _ <| .imp (.disj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) (.mem ..)

theorem repeats_delta (X K L F G : Term m) : (repeats_m X K L F G).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .existsMem _ <| .conj (.mem ..) (fits_delta ..)

theorem consistent_delta (X K F G : Term m) : (consistent_m X K F G).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) (.neg (rd_entry0_delta_l ..))

theorem opposite_delta (K F G i j : Term m) : (opposite_m K F G i j).IsDelta0 :=
  .existsMem _ <| .disj (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
    (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

theorem linked_delta (X K F G W : Term m) : (linked_m X K F G W).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .imp (.neg (.atom ..))
    (.disj (opposite_delta ..) (rd_entry0_delta_l ..))

theorem data_delta (X K L F G W : Term m) : (data_m X K L F G W).IsDelta0 :=
  .conj (repeats_delta ..) (.conj (consistent_delta ..) (linked_delta ..))

end Last
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
variable {X Y F γ i B R : M.Domain} {Z W : A.N.Domain}
namespace Stage
variable {A : Mixed M} (t : A.Stage i) {Z W : A.N.Domain}
open Last

theorem data_iff (X K L : M.Domain) (F G W : t.N.Domain) :
    Data_d (S := t.N) (t.e X) (t.e K) (t.e L) F G W ↔
      Data_d (S := A.N) (A.e X) (A.e K) (A.e L) (t.j F) (t.j G) (t.j W) := by
  rw [← t.commute X,← t.commute K,← t.commute L]
  let ρ : Env t.N 6 := ⟨![t.e X,t.e K,t.e L,F,G,W],fun _ => F⟩
  exact (data_sat_l t.map.zfc.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5)).symm.trans
    ((delta0_image_l t.j t.pre.injective t.pre.full (data_delta ..) ρ).trans
      (data_sat_l A.map.zfc.1 _ _ _ _ _ _ _))

end Stage
end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
