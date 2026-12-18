import InfinitaryCombinatorics.Forcing.Boolean.ConcreteLocalCategory
import CategoryEquality

/-! Uniformity and covering of the meager ideal via eventual difference. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open BaireCategory

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate CategoryEd_d / categoryEd_m () bound in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) →
    ∃ S N a v n l, spectrum_sat_l(w,S,N,a,v,n,l) ∧
      diffBound_sat_l(w,n) ∧ diffDom_sat_l(w,v) ∧
      (∀ h, Formula.satisfies_isFunctionFromTo_iff(h,w,w) → WidthCoding.positive_sat_l(w,h) →
        antiBound_sat_l(w,h,n) ∧ antiDom_sat_l(w,h,v)) ∧
      ∀ k, (non_sat_l(w,S,N,k) ↔ diffBound_sat_l(w,k)) ∧
        (cov_sat_l(w,S,N,k) ↔ diffDom_sat_l(w,k))⟫
end

def categoryEd : Sentence := ⟨categoryEd_m,categoryEd_m_freeClosed⟩

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC) {w S N n v : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
include Z hw

theoremₛ difference_iff (space : Space_d pairs w S N) (k : M.Domain) :
    (Non_d pairs w S N k ↔ DiffBound_d pairs w k) ∧
    (Cov_d pairs w S N k ↔ DiffDom_d pairs w k) :=
  category_equivalence Z hw space (different_iff Z hw) k

theoremₛ difference_values (space : Space_d pairs w S N)
    (hn : Non_d pairs w S N n) (hv : Cov_d pairs w S N v) :
    DiffBound_d pairs w n ∧ DiffDom_d pairs w v ∧ ∀ h,
      M.IsSetFunctionFromTo pairs h w w → WidthCoding.Positive_d M w h →
        AntiBound_d pairs w h n ∧ AntiDom_d pairs w h v := by
  have b := (difference_iff Z hw space n).1.mp hn
  have d := (difference_iff Z hw space v).2.mp hv
  exact ⟨b,d,fun _ fh pos =>
    ⟨(anti_iff Z hw fh pos n).1.mpr b,(anti_iff Z hw fh pos v).2.mpr d⟩⟩

end Iteration

/-- The category characterizations and their consequences for every
anti-localization width with infinite positive support. -/
theoremₛ derives_categoryEd : Derives ZFC categoryEd := by
  apply Iteration.derive
  intro M z η
  apply (categoryEd_sat_l (pairing z) z.1 η).mpr
  intro w hw
  obtain_dep ⟨_,_,S,N,a,v,n,l,_,_,_,_,spec,_⟩ := realizes z w hw
  obtain ⟨b,d,anti⟩ := Iteration.difference_values z hw spec.1 spec.2.2.2.1 spec.2.2.1
  exact ⟨S,N,a,v,n,l,spec,b,d,anti,Iteration.difference_iff z hw spec.1⟩

end InfinitaryCombinatorics.Forcing.Boolean
