import Formalizations.CHBracket.CutAbsolute
import Formalizations.CHBracket.ColorReading

/-!
# Turning a reading relation into a name for open sets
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
namespace Reading
open Palette

set_predicate Generated_d / generated_m (B R W Y F i p) in S :=
  ⟪∃ z ∈ W, ∃ s ∈ B, kpair0_sat_l(z,i,s) ∧ rd_entry0_sat_l(p,s,R) ∧
    ∃ q ∈ Y, q ∈ B ∧ rd_entry0_sat_l(z,q,F) ∧ rd_entry0_sat_l(p,q,R)⟫

theorem generated_delta {n} (B R W Y F i p : Term n) :
    (generated_m B R W Y F i p).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .existsMem _ <| .conj (.mem ..) <| .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

end Reading

namespace TransitiveModel
variable (M : TransitiveModel S)
open Cuts.Reading

theorem generated (B R W Y F i p : M.X.Domain) :
    Generated_d (S := M.X) B R W Y F i p ↔ Generated_d (S := S) B.val R.val W.val Y.val F.val i.val p.val := by
  let ρ : Env M.X 7 := ⟨![B,R,W,Y,F,i,p],fun _ => B⟩
  exact (generated_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((M.delta (generated_delta ..) ρ).trans (generated_sat_l M.z.1 _ _ _ _ _ _ _ _))

theorem generators (I B R W Y F : M.X.Domain) :
    ∃ T, S.mem T M.U ∧ ∀ i p, S.mem i I.val → S.mem p B.val →
      (Rd_entry_d i p T ↔ Generated_d (S := S) B.val R.val W.val Y.val F.val i p) := by
  have K := ZFCMinus.models_kp_l M.theory
  have sep : Sep_schema_d M.X := M.separation
  obtain ⟨D,d⟩ := KP.kprod_exists_l K I B
  obtainₛ T, t := ⟪z ∈ D | ∃ i p, kpair0_sat_l(z,i,p) ∧ generated_sat_l(B,R,W,Y,F,i,p)⟫ via sep
  have h : Table I B T (Generated_d (S := M.X) B R W Y F) := cut_table K d t
  refine ⟨_,T.property,fun i p l m => ?_⟩
  let a : M.X.Domain := ⟨_,M.down I.property l⟩
  let b : M.X.Domain := ⟨_,M.down B.property m⟩
  exact (M.entry a b T).symm.trans ((h.2 _ _).trans
    ((and_iff_right l).trans ((and_iff_right m).trans (M.generated ..))))

end TransitiveModel
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
