import InfinitaryCombinatorics.Forcing.Boolean.RealCover
import InfinitaryCombinatorics.Forcing.LaverValues
import InfinitaryCombinatorics.Forcing.MathiasValues
import InfinitaryCombinatorics.Forcing.MillerValues
import InfinitaryCombinatorics.Forcing.LocalizerValues
import InfinitaryCombinatorics.Forcing.SacksMaster
import InfinitaryCombinatorics.Forcing.SacksCodes
import InfinitaryCombinatorics.Forcing.RandomReal

/-! Single-step extensions of a CH ground. For a small proper poset
a local cover suffices even when its Boolean completion is large. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal Invariants

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate CHValues_d / chValues_m () bound in M using I :=
  ⟪∃ w k P, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isCardinalOf_iff(k,P) ∧
    boundAt_sat_l(w,k) ∧ domAt_sat_l(w,k) ∧ splitAt_sat_l(w,k) ∧ reapingAt_sat_l(w,k)⟫

def chValues : Sentence := ⟨chValues_m,chValues_m_freeClosed⟩

theorem ch_top (cover : BaireCover B ℵ₁)
    (baire : BaireSlalomValues B ℵ₁) (split : SplittingValues B ℵ₁) :
    sentence B chValues = ⊤ := by
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨P,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  have cont := U.continuum_of_le hp (U.power_le_of_cover hp cover) split.1
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (chValues_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,P,U.omega_name,U.first_uncountable split.2.1,hp,cont,U.bound_at baire.1.1,
      U.dom_at baire.1.2,U.split_at split.2.1,U.reaping_at split.1⟩

variable (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
include ch

theorem proper_ch_top {P : Type} [Preorder P] (proper : ProperOnClub P) (size : #P ≤ 𝔠) :
    sentence (Completion P) chValues = ⊤ :=
  ch_top (by rw [← ch]; exact (proper.continuum size).2.2)
    (proper.baire_slalom_ch size ch) (proper.splitting_ch size ch)

theorem single_step :
    sentence MadMiller.Algebra chValues = ⊤ ∧
    sentence (Completion Mathias.Poset) chValues = ⊤ ∧
    sentence Laver.Algebra chValues = ⊤ ∧
    sentence (Completion Sacks.Poset) chValues = ⊤ ∧
    sentence Random.Algebra chValues = ⊤ ∧
    sentence (Completion (Cohen.Poset ℕ)) chValues = ⊤ ∧
    (∀ R : ℕ → ℕ → Prop, sentence (Completion (Stem.Poset R)) chValues = ⊤) ∧
    (∀ h, Localizer.Grows h → sentence (Localizer.Algebra h) chValues = ⊤) := by
  have miller := MadMiller.invariants_ch ch
  have mathias := Mathias.invariants_ch ch
  have laver := Laver.invariants_ch ch
  refine ⟨ch_top ?_ miller.1 miller.2, ch_top ?_ mathias.1 mathias.2,
    ch_top ?_ laver.1 laver.2.1, proper_ch_top ch Sacks.properOnClub Sacks.size,
    proper_ch_top ch (Random.ccc Cichon.law).properOnClub (Random.size Cichon.law),
    proper_ch_top ch (Cohen.knaster ℕ).ccc.properOnClub ?_,?_,?_⟩
  · rw [← ch]
    exact (MadMiller.properOnClub.continuum MadMiller.size).2.2
  · rw [← ch]
    exact (Mathias.properOnClub.continuum Mathias.size).2.2
  · rw [← ch]
    exact (Laver.properOnClub.continuum Laver.size).2.2
  · have le : #(Cohen.Poset ℕ) ≤ #(Finset (ℕ × ℕ)) :=
      mk_le_of_injective (f := Cohen.graph) (fun _ _ e => Subtype.ext e)
    exact le.trans ((mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum)
  · intro R
    obtain ⟨b,s,_⟩ := Stem.invariants_ch R ch
    refine ch_top ?_ b s
    rw [← ch]
    exact ((Stem.sigmaCentered R).sigmaLinked.knaster.ccc.properOnClub.continuum (Stem.size R)).2.2
  · intro h grow
    obtain ⟨b,s,_⟩ := Localizer.invariants_ch grow ch
    refine ch_top ?_ b s
    rw [← ch]
    exact ((Localizer.sigmaLinked grow).knaster.ccc.properOnClub.continuum (Localizer.size h)).2.2

theorem single_step_consistent :
    Consistent (YesMetaZFC.SetTheory.Theory.insert chValues ZFC) :=
  zfc_consistent_insert ((single_step ch).1.trans_ne top_ne_bot)

end InfinitaryCombinatorics.Forcing.Boolean
