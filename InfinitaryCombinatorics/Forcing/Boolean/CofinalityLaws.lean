import InfinitaryCombinatorics.Forcing.Boolean.CofinalityMinima

/-! Cofinality and regularity restrictions in the terminal sentence language. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values


open Characteristics

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate FiveMinima_d / fiveMinima_m (w p h s b d α γ) in M using I :=
  ⟪pAt_sat_l(w,p) ∧ hAt_sat_l(w,h) ∧ splitAt_sat_l(w,s) ∧ boundAt_sat_l(w,b) ∧
    domAt_sat_l(w,d) ∧ Formula.satisfies_isCofinality_iff(α,s) ∧
    Formula.satisfies_isCofinality_iff(γ,d)⟫

set_predicate CofinalityLaws_d / cofinalityLaws_m () bound in M using I :=
  ⟪∀ w P, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    (∃ p h s b d α γ, FiveMinima_d(w,p,h,s,b,d,α,γ)) ∧
    (∀ p h s b d α γ, FiveMinima_d(w,p,h,s,b,d,α,γ) →
      w ∈ p ∧ (Formula.satisfies_extensionalEq_iff_eq(p,h) ∨ p ∈ h) ∧ (Formula.satisfies_extensionalEq_iff_eq(h,α) ∨ h ∈ α) ∧ (Formula.satisfies_extensionalEq_iff_eq(h,b) ∨ h ∈ b) ∧
      (Formula.satisfies_extensionalEq_iff_eq(b,γ) ∨ b ∈ γ) ∧ (Formula.satisfies_extensionalEq_iff_eq(s,γ) ∨ s ∈ γ) ∧
      Formula.satisfies_isRegularCardinal_iff(h) ∧ Formula.satisfies_isRegularCardinal_iff(b)) ∧
    ∀ c, Formula.satisfies_isCardinalOf_iff(c,P) → splitAt_sat_l(w,c) →
      Formula.satisfies_isRegularCardinal_iff(c)⟫

end

def cofinalityLaws : Sentence := ⟨cofinalityLaws_m,cofinalityLaws_m_freeClosed⟩

/-- Existence, regularity of 𝔥 and 𝔟, and
𝔭 ≤ 𝔥 ≤ min{cf(𝔰), 𝔟}, max{𝔟, 𝔰} ≤ cf(𝔡).
In particular 𝔰 = 𝔠 entails regularity of the continuum. -/
theoremₛ derives_cofinalityLaws : Derives ZFC cofinalityLaws := by
  apply Iteration.derive
  intro M z η
  apply (cofinalityLaws_sat_l (pairing z) z.1 η).mpr
  intro w P hw power
  obtainₛ N, space := ⟪w ⟶ w⟫ using (pairing z)
  refine ⟨?_,?_,fun c cont sn =>
    regular_of_split_continuum z hw power cont (Iteration.read_split z hw sn)⟩
  · obtain_dep ⟨p,h,s,α,pn,hn,sn,cf⟩ := Characteristics.existence z hw power
    obtain_dep ⟨b,d,γ,bn,dn,cd⟩ := bd_existence z hw space
    exact ⟨p,h,s,b,d,α,γ,pn,hn,Iteration.split_at z hw sn,Iteration.bound_at z hw bn,
      Iteration.dom_at z hw dn,cf,cd⟩
  rintro p h s b d α γ ⟨pn,hn,sp,bound,dom,cf,cd⟩
  have sn := Iteration.read_split z hw sp
  have bn := Iteration.read_bound z hw bound
  have dn := Iteration.read_dom z hw dom
  exact ⟨p_large z hw power pn,p_le_h z hw power pn hn,h_le_cf_s z hw power hn sn cf,
    h_le_b z hw power space hn bn,b_le_cf_d z hw space bn dn cd,s_le_cf_d z hw power space sn dn cd,
    h_regular z hw power hn,b_regular z hw space bn⟩

end InfinitaryCombinatorics.Forcing.Boolean
