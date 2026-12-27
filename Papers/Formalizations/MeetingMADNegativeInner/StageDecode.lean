import Formalizations.MeetingMADNegativeInner.DiamondDecode
import DiamondExistence

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Jensen
open scoped YesMetaZFC.Tactic.Slim

namespace Formalizations.MeetingMADNegativeInner

noncomputable section

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) (K : M.Models KP) in
set_predicate DecodedName_d / decodedName_m (g w om α F H b guess B r) in M using I, K :=
  ⟪name_sat_l(B,r) ∧ ∀ s p, entry_sat_l(s,p,r) ↔
    p ∈ B ∧ DecodeEdge_d(g,w,om,α,F,H,b,guess,s,p)⟫

variable (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- At every stage and for every possible guessed subset, regardless of
whether it is a correct guess, the stage prefix name is *uniquely* determined
by one fixed object formula and the earlier row history. -/
theorem decodedName_exists_unique {g w om α F H b guess B : M.Domain}
    (base : M.mem b B) :
    ∃ r, DecodedName_d I g w om α F H b guess B r ∧
      ∀ r', DecodedName_d I g w om α F H b guess B r' → r' = r := by
  obtain ⟨W,hW⟩ := ZF.exists_cartesianProduct Z I α om
  obtain ⟨r,nr,gr,_⟩ := decoded_name C base hW
  refine ⟨r,⟨nr,gr⟩,fun r' ⟨nr',gr'⟩ => ?_⟩
  have pairs {r : M.Domain} (h : Name_d M B r) :
      ∀ v, M.mem v r → ∃ a b, KPair_d M v a b := by
    obtain ⟨S,hr,hS⟩ := h
    intro v hv
    obtain ⟨a,b,p,_,_⟩ := hS r hr v hv
    exact ⟨a,b,p⟩
  exact entry_ext_l M Z.1 (pairs nr') (pairs nr) (fun s p => (gr' s p).trans (gr s p).symm)

/-- An actual diamond book is fixed before any final code is selected; at
every club and internal target its checked entry is the exact initial trace.
This wrapper exposes the literal membership form used by the decoder. -/
theorem diamondBook_exact (γ S : M.Domain)
    (d : Diamond.Exists_d γ S) :
    ∃ P book, M.IsPowerSetOf P γ ∧ Diamond.Sequence_d γ S P book ∧
      ∀ T D, M.MemberSubset T γ → Oc_club_d γ D →
        ∃ a guess, M.mem a D ∧ M.mem a S ∧ Rd_entry_d a guess book ∧
          (∀ t, M.mem t guess ↔ M.mem t T ∧ M.mem t a) := by
  obtain ⟨P,book,pow,seq⟩ := d
  refine ⟨P,book,pow,seq,fun T D sub club => ?_⟩
  obtain ⟨a,ad,as',guess,entry,tr⟩ := (Diamond.sequence_iff.mp seq).2.2 T D sub club
  exact ⟨a,guess,ad,as',entry,tr⟩

#print axioms decodedName_exists_unique
#print axioms diamondBook_exact

end

end Formalizations.MeetingMADNegativeInner
