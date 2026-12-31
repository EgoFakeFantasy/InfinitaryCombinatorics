import Formalizations.CHBracket.OrdinalEmbeddings
import Formalizations.CHBracket.CutAbsolute
import Formalizations.CHBracket.ReflectTests

/-!
# A bounded test for two label columns to have a common witness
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
namespace Reflection

set_predicate Overlap_d / overlap_m (B R X g i r s) in S :=
  ⟪∃ p ∈ B, rd_entry0_sat_l(p,g,R) ∧ Hit_d(B,R,X,i,r,p) ∧ Hit_d(B,R,X,i,s,p)⟫

set_predicate Conflicts_d / conflicts_m (U B R X g r s Y) in S :=
  ⟪∀ i ∈ U, i ∈ Y ↔ Overlap_d(B,R,X,g,i,r,s)⟫

variable {n : ℕ}

theorem overlap_delta (B R X g i r s : Term n) : (overlap_m B R X g i r s).IsDelta0 :=
  .existsMem _ <| .conj (rd_entry0_delta_l ..) <| .conj (hit_delta ..) (hit_delta ..)

theorem conflicts_delta (U B R X g r s Y : Term n) :
    (conflicts_m U B R X g r s Y).IsDelta0 :=
  .forallMem _ <| .iff (.mem ..) (overlap_delta ..)

end Reflection

open Cuts.Reflection

namespace TransitiveModel
variable (M : TransitiveModel S)

theorem conflicts (U B R X g r s Y : M.X.Domain) :
    Conflicts_d (S := M.X) U B R X g r s Y ↔ Conflicts_d (S := S) U.val B.val R.val X.val g.val r.val s.val Y.val := by
  let ρ : Env M.X 8 := ⟨![U,B,R,X,g,r,s,Y],fun _ => U⟩
  exact (conflicts_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((M.delta (conflicts_delta ..) ρ).trans (conflicts_sat_l M.z.1 _ _ _ _ _ _ _ _ _))

end TransitiveModel

namespace Embedding
variable {M N : TransitiveModel S} (e : Embedding M N)

theorem conflicts (U B R X g r s Y : M.X.Domain) :
    Conflicts_d U.val B.val R.val X.val g.val r.val s.val Y.val ↔
      Conflicts_d (e.map U).val (e.map B).val (e.map R).val (e.map X).val (e.map g).val (e.map r).val (e.map s).val (e.map Y).val := by
  let ρ : Env M.X 8 := ⟨![U,B,R,X,g,r,s,Y],fun _ => U⟩
  rw [← M.conflicts U B R X g r s Y,← N.conflicts (e.map U) (e.map B) (e.map R) (e.map X) (e.map g) (e.map r) (e.map s) (e.map Y)]
  exact (conflicts_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((e.transfer (conflicts_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl) ρ).trans
      (conflicts_sat_l N.ext _ _ _ _ _ _ _ _ _))

end Embedding

theorem TransitiveModel.conflict_set (M : TransitiveModel S) (U B R X g r s : M.X.Domain) :
    ∃ Y : M.X.Domain, S.MemberSubset Y.val U.val ∧
      Conflicts_d (S := S) U.val B.val R.val X.val g.val r.val s.val Y.val := by
  have K := ZFCMinus.models_kp_l M.theory
  have sep : Sep_schema_d M.X := M.separation
  obtainₛ Y, h := ⟪i ∈ U | overlap_sat_l(B,R,X,g,i,r,s)⟫ via sep
  refine ⟨Y,fun i k => ?_,(M.conflicts ..).mp fun i m => (h _).trans (and_iff_right m)⟩
  exact ((h ⟨_,M.down Y.property k⟩).mp k).1

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
