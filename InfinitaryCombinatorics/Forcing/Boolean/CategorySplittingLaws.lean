import InfinitaryCombinatorics.Forcing.Boolean.CategoryBounds

/-! Simultaneous splitting and reaping in the derivation kernel. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open BaireCategory

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate CategorySplitting_d / categorySplitting_m () bound in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) → ∃ S N a v n l s t r,
    spectrum_sat_l(w,S,N,a,v,n,l) ∧ splitAt_sat_l(w,s) ∧ omegaSplitAt_sat_l(w,t) ∧
    reapingAt_sat_l(w,r) ∧ (Formula.satisfies_extensionalEq_iff_eq(s,t) ∨ s ∈ t) ∧
    (Formula.satisfies_extensionalEq_iff_eq(t,n) ∨ t ∈ n) ∧
    (Formula.satisfies_extensionalEq_iff_eq(v,r) ∨ v ∈ r)⟫

def categorySplitting : Sentence := ⟨categorySplitting_m,categorySplitting_m_freeClosed⟩

/-- 𝔰 ≤ 𝔰ω ≤ non(ℳ) and cov(ℳ) ≤ 𝔯, with existence of all the minima. -/
theoremₛ derives_categorySplitting : Derives ZFC categorySplitting := by
  apply Iteration.derive
  intro M z η
  apply (categorySplitting_sat_l (pairing z) z.1 η).mpr
  intro w hw
  obtain_dep ⟨P,_,S,N,a,v,n,l,_,_,power,_,spec,_⟩ := realizes z w hw
  obtain_dep ⟨_,_,s,_,_,_,hs,_⟩ := Characteristics.existence z hw power
  have sn := Iteration.split_at z hw hs
  obtain_dep ⟨t,tn⟩ := Iteration.simultaneous_min z hw spec.1 spec.2.2.2.1
  obtain_dep ⟨r,rn⟩ := Iteration.reaping_min z hw power
  exact ⟨S,N,a,v,n,l,s,t,r,spec,sn,tn,rn,Iteration.split_le_simultaneous z hw sn tn,
    Iteration.simultaneous_le_non z hw spec.1 tn spec.2.2.2.1,
    Iteration.cov_le_reaping z hw spec.1 spec.2.2.1 rn⟩

end InfinitaryCombinatorics.Forcing.Boolean
