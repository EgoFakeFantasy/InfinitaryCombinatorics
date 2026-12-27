import Formalizations.CHBracket.TransferCertificate

/-!
# The two formulas for the collision test

The first sees a ground vertex label below one root condition.
The second asserts that the whole pattern lacks a certificate.
The latter uses parameters that need only live in the first ultrapower.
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
open Palette

namespace Transfer

set_predicate Trial_d / trial_m (B R X g z t) in S :=
  ⟪t ∈ B ∧ rd_entry0_sat_l(t,g,R) ∧ ∃ q ∈ B, rd_entry0_sat_l(z,q,X) ∧ rd_entry0_sat_l(t,q,R)⟫

theorem trial_delta {n} (B R X g z t : Term n) : (trial_m B R X g z t).IsDelta0 :=
  .conj (.mem ..) <| .conj (rd_entry0_delta_l ..) <| .existsMem _ <|
    .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

def prior : BinarySchema 4 where
  code := closedₛ trial_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest

theorem prior_read (e : Extensional S) (ρ : Env S 4) (z t : S.Domain) :
    prior.denote ρ z t ↔ Trial_d (S := S) (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) z t := by
  simp only [prior,BinarySchema.denote_iff,Definitional.ClosedFormula.erase_of_open]
  exact trial_sat_l e _ (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest

def denial : BinarySchema 12 where
  code := closedₛ fails_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 1) .newest

theorem denial_read (e : Extensional S) (ρ : Env S 12) (z t : S.Domain) :
    denial.denote ρ z t ↔ Fails_d (S := S) (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) (ρ.bound 9) (ρ.bound 10) (ρ.bound 11) z t := by
  simp only [denial,BinarySchema.denote_iff,Definitional.ClosedFormula.erase_of_open]
  exact fails_sat_l e _ (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 1) .newest

end Transfer
open Transfer
namespace TransitiveModel
variable (M : TransitiveModel S)

theorem trial (B R X g z t : M.X.Domain) :
    Trial_d (S := M.X) B R X g z t ↔ Trial_d (S := S) B.val R.val X.val g.val z.val t.val := by
  let ρ : Env M.X 6 := ⟨![B,R,X,g,z,t],fun _ => B⟩
  exact (trial_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
    ((M.delta (trial_delta ..) ρ).trans (trial_sat_l M.z.1 _ _ _ _ _ _ _))

end TransitiveModel
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
