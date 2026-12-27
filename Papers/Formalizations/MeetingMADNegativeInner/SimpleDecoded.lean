import Formalizations.MeetingMADNegativeInner.StageInput

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Formalizations.MeetingMADNegativeInner

universe u
variable {M : Structure.{u}}

/-- A genuine named graph whose entries are checked elements of W and whose
coefficients lie in B is exactly the library Simple_d name. -/
theorem simple_of_checked_entries {b B W r : M.Domain}
    (nr : Name_d M B r)
    (hs : ∀ s p, Entry_d M s p r → ∃ z, M.mem z W ∧ Check_d M b z s) :
    Submatrix.Simple_d M b B W r := by
  obtain ⟨S,hr,hS⟩ := nr
  intro x hx
  obtain ⟨s,p,pair,sS,pB⟩ := hS r hr x hx
  obtain ⟨z,zW,cs⟩ := hs s p ⟨x,pair,hx⟩
  exact ⟨s,p,pB,pair,z,zW,cs⟩

#print axioms simple_of_checked_entries

end Formalizations.MeetingMADNegativeInner
