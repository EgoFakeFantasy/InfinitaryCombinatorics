import InfinitaryCombinatorics.Forcing.Boolean.MAD
import InfinitaryCombinatorics.Forcing.Boolean.SingleStep
import InfinitaryCombinatorics.Forcing.ProperFamilies

/-! Joint CH values on the completion of any small proper forcing. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal Invariants

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate CHFamilies_d / chFamilies_m () bound in M using I :=
  ⟪∃ w k P, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isCardinalOf_iff(k,P) ∧
    boundAt_sat_l(w,k) ∧ domAt_sat_l(w,k) ∧ splitAt_sat_l(w,k) ∧ reapingAt_sat_l(w,k) ∧
    ultraAt_sat_l(w,k) ∧ adAt_sat_l(w,k)⟫

def chFamilies : Sentence := ⟨chFamilies_m,chFamilies_m_freeClosed⟩

variable (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
include ch

theorem proper_families {P : Type} [Preorder P] [Nonempty P]
    (proper : ProperOnClub P) (size : #P ≤ 𝔠) :
    sentence (Completion P) chFamilies = ⊤ := by
  have baire := proper.baire_slalom_ch size ch
  have split := proper.splitting_ch size ch
  have fam := proper.families_ch size ch
  have cover : BaireCover (Completion P) ℵ₁ := by
    rw [← ch]
    exact (proper.continuum size).2.2
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨X,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  have cont := U.continuum_of_le hp (U.power_le_of_cover hp cover) split.1
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (chFamilies_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,X,U.omega_name,U.first_uncountable split.2.1,hp,cont,U.bound_at baire.1.1,
      U.dom_at baire.1.2,U.split_at split.2.1,U.reaping_at split.1,U.ultra_at fam.2.1,U.ad_at fam.1⟩

theorem family_steps :
    sentence MadMiller.Algebra chFamilies = ⊤ ∧
    sentence (Completion Mathias.Poset) chFamilies = ⊤ ∧
    sentence Laver.Algebra chFamilies = ⊤ ∧
    sentence (Completion Sacks.Poset) chFamilies = ⊤ ∧
    sentence Random.Algebra chFamilies = ⊤ ∧
    sentence (Completion (Cohen.Poset ℕ)) chFamilies = ⊤ ∧
    (∀ R : ℕ → ℕ → Prop, sentence (Completion (Stem.Poset R)) chFamilies = ⊤) ∧
    (∀ h, Localizer.Grows h → sentence (Localizer.Algebra h) chFamilies = ⊤) := by
  refine ⟨proper_families ch MadMiller.properOnClub MadMiller.size,
    proper_families ch Mathias.properOnClub Mathias.size,
    proper_families ch Laver.properOnClub Laver.size,
    proper_families ch Sacks.properOnClub Sacks.size,
    proper_families ch (Random.ccc Cichon.law).properOnClub (Random.size Cichon.law),
    proper_families ch (Cohen.knaster ℕ).ccc.properOnClub ?_,
    fun R => proper_families ch (Stem.sigmaCentered R).sigmaLinked.knaster.ccc.properOnClub (Stem.size R),
    fun h grow => proper_families ch (Localizer.sigmaLinked grow).knaster.ccc.properOnClub
      (Localizer.size h)⟩
  have le : #(Cohen.Poset ℕ) ≤ #(Finset (ℕ × ℕ)) :=
    mk_le_of_injective (f := Cohen.graph) (fun _ _ e => Subtype.ext e)
  exact le.trans ((mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum)

theorem family_steps_consistent :
    Consistent (YesMetaZFC.SetTheory.Theory.insert chFamilies ZFC) :=
  zfc_consistent_insert ((family_steps ch).1.trans_ne top_ne_bot)

end InfinitaryCombinatorics.Forcing.Boolean
