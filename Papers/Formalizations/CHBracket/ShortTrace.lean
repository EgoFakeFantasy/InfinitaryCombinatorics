import Formalizations.CHBracket.RelativeTables
import Formalizations.CHBracket.AlternatingRule

/-!
# A bounded reading of a subset of any small ground set

Only a single positive witness per true index is needed. Choose these
witnesses in the extension and bound the possible codes by the chain
condition. The restriction of the original reading to these codes
preserves its value at the actual generic.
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

set_predicate Select_d / select_m (G R i q) in S :=
  ⟪(∃ p ∈ G, rd_entry0_sat_l(i,p,R)) → q ∈ G ∧ rd_entry0_sat_l(i,q,R)⟫

include Z in
theoremₛ select_witness {G} (v : ∃ x, S.mem x κ) (b : S.MemberSubset G κ)
    (X R : S.Domain) :
    ∃ F, S.IsSetFunctionFromTo pairs F X κ ∧
      ∀ i q, Rd_entry_d i q F → Select_d (S := S) G R i q := by
  let ρ := ((Definable.nilEnv G).push G).push R
  let φ : BinarySchema 2 := {
    code := closedₛ select_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i q : φ.denote ρ i q ↔ Select_d (S := S) G R i q :=
    readₛ select_sat_l Z.1 ((ρ.push i).push q) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨F,f,u⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := κ) (by
    intro i k
    by_cases h : ∃ p, S.mem p G ∧ Rd_entry_d i p R
    · obtain ⟨p,a,g⟩ := h
      exact ⟨_,b _ a,(read i p).mpr (fun _ => ⟨a,g⟩)⟩
    obtain ⟨p,k⟩ := v
    exact ⟨_,k,(read i p).mpr (fun m => (h m).elim)⟩)
  exact ⟨F,f,fun i q a => (read i q).mp (u _ _ a)⟩

include Z in
theoremₛ compose_trace (X B D F T : S.Domain) :
    ∃ R, Table X B R (fun i p => ∃ d, S.mem d D ∧ Rd_entry_d d p F ∧ Rd_entry_d d i T) := by
  obtain ⟨A,a⟩ := KP.kprod_exists_l kp X B
  obtainₛ R, r := ⟪z ∈ A | ∃ i p, kpair0_sat_l(z,i,p) ∧
    ∃ d ∈ D, Rd_entry_d(d,p,F) ∧ Rd_entry_d(d,i,T)⟫
  exact ⟨R,cut_table kp a r⟩

include Z in
theoremₛ trim_trace (X B F : S.Domain) :
    ∃ R, Table X B R (fun i p => Rd_entry_d i p F) := by
  obtain ⟨A,a⟩ := KP.kprod_exists_l kp X B
  obtainₛ R, r := ⟪z ∈ A | ∃ i p, kpair0_sat_l(z,i,p) ∧ Rd_entry_d(i,p,F)⟫
  exact ⟨R,cut_table kp a r⟩

end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
