import InfinitaryCombinatorics.Forcing.Boolean.LocalSpectrum

/-! The arbitrary-width ZFC theorem and its forcing and consistency applications.
Every width in the extension is quantified over inside the final sentence. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values


section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Growing_d / growing_m (w h) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,w,w) ∧ ∀ m ∈ w, growth_sat_l(w,h,m)⟫

set_predicate LocalLaws_d / localLaws_m () bound in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) →
    ∃ P c b d, Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isCardinalOf_iff(c,P) ∧
      boundAt_sat_l(w,b) ∧ domAt_sat_l(w,d) ∧
      ∀ h, Growing_d(w,h) →
        (∃ a e, locBound_sat_l(w,h,a) ∧ locDom_sat_l(w,h,e) ∧ w ∈ a ∧
          (Formula.satisfies_extensionalEq_iff_eq(a,b) ∨ a ∈ b) ∧
          (Formula.satisfies_extensionalEq_iff_eq(d,e) ∨ d ∈ e) ∧
          (Formula.satisfies_extensionalEq_iff_eq(e,c) ∨ e ∈ c)) ∧
        ∀ t, Growing_d(w,t) → ∀ μ, (locBound_sat_l(w,h,μ) ↔ locBound_sat_l(w,t,μ)) ∧
          (locDom_sat_l(w,h,μ) ↔ locDom_sat_l(w,t,μ))⟫

set_predicate LocalWidths_d / localWidths_m () bound in M using I :=
  ⟪∃ w k c P, longDom_sat_l(w,k,c,P) ∧ nextCard_sat_l(k,c) ∧
    boundAt_sat_l(w,c) ∧ familiesAt_sat_l(w,c) ∧
    ∀ h, Growing_d(w,h) → locBound_sat_l(w,h,c) ∧ locDom_sat_l(w,h,c)⟫
end

def localLaws : Sentence := ⟨localLaws_m,localLaws_m_freeClosed⟩
def localWidths : Sentence := ⟨localWidths_m,localWidths_m_freeClosed⟩

theoremₛ derives_localLaws : Derives ZFC localLaws := by
  apply Iteration.derive
  intro M z η
  apply (localLaws_sat_l (pairing z) z.1 η).mpr
  intro w hw
  obtainₛ P, power := ⟪𝒫(w)⟫
  obtain_dep ⟨c,cont⟩ := ZFC.cardinal_rep_l (pairing z) z P
  obtainₛ N, space := ⟪w ⟶ w⟫ using (pairing z)
  obtain_dep ⟨b,d,_,bn,dn,_⟩ := Characteristics.bd_existence z hw space
  have ub := Iteration.bound_at z hw bn
  have dom := Iteration.dom_at z hw dn
  exact ⟨P,c,b,d,power,cont,ub,dom,fun h gh =>
    ⟨Iteration.loc_spectrum z hw gh.1 gh.2 power cont ub dom,
      fun t gt => Iteration.loc_iff z hw gh.1 gt.1 gh.2 gt.2⟩⟩

namespace Iteration

variable {M : Structure.{1}}

theoremₛ all_local_widths (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η largeLocalizer.formula) :
    Formula.satisfies η localWidths.formula := by
  obtain_dep ⟨w,k,c,P,h,hd,next,b,all,fh,gh,ub,dom⟩ :=
    (largeLocalizer_sat_l (pairing z) z.1 η).mp sat
  refine (localWidths_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,hd,next,b,all,?_⟩
  intro t gt
  have same := loc_iff z hd.1 fh gt.1 gh gt.2 c
  exact ⟨same.1.mp ub,same.2.mp dom⟩

theoremₛ widths_read (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η Localization.terminal.formula) :
    Formula.satisfies η localWidths.formula ∧ Formula.satisfies η largeLocalizer.formula :=
  let row := (high_localizer z η sat).1
  ⟨all_local_widths z η row,row⟩

end Iteration

def buildLocalizationWidths := Definable.chainResult Localization.formula localWidths

theoremₛ derives_buildLocalizationWidths : Derives ZFC buildLocalizationWidths :=
  Definable.derives_chain_result _ _ Localization.chain
    (Iteration.localization_result.map
      (Iteration.read_small (c := largeLocalizer) Iteration.widths_read))

def localWidthsTheory : SetTheory.Theory :=
  YesMetaZFC.SetTheory.Theory.insert localWidths
    (YesMetaZFC.SetTheory.Theory.insert largeLocalizer familyTheory)

theoremₛ localization_widths_model : ∃ M : Structure.{1}, M.Models localWidthsTheory := by
  obtain_dep ⟨M,h⟩ := localization_families_model
  have z : M.Models ZFC := ⟨h.1,fun s hs => h.2 s (.inr (.inr (.inr (.inl hs))))⟩
  refine ⟨M,h.1,fun s hs => ?_⟩
  rcases hs with rfl | prev
  · have sat := h.2 largeLocalizer (.inl rfl)
    rw [Structure.satisfiesSentence_iff] at sat ⊢
    exact fun f => Iteration.all_local_widths z ⟨Fin.elim0,f⟩ (sat f)
  exact h.2 _ prev

theorem localization_widths_concrete : Consistent localWidthsTheory := by
  obtain ⟨_,h⟩ := localization_widths_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
