import InfinitaryCombinatorics.InnerModel.Guessing.Initial

/-! # Small meeting families inside arbitrary models of ZFC

A hit is defined by the actual intersection and an internal bijection
with ω. Every entry, including entries not used in a given test, also
has an internal bijection with ω.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Hit / hit_m (w Y X) in M using I :=
  ⟪∃ U, (∀ x, x ∈ U ↔ x ∈ Y ∧ x ∈ X) ∧ Formula.satisfies_equinumerous_iff(U,w)⟫

set_predicate MeetingFamily / meetingFamily_m (w θ κ P) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(P,κ) ∧
    (∀ Y ∈ P, Y ⊆ κ ∧ Formula.satisfies_equinumerous_iff(Y,w)) ∧
    ∀ X, X ⊆ κ → Formula.satisfies_equinumerous_iff(X,θ) → ∃ Y ∈ P, Hit(w,Y,X)⟫

set_predicate HasMeeting / hasMeeting_m (w θ κ) in M using I :=
  ⟪∃ P, MeetingFamily(w,θ,κ,P)⟫

set_predicate MeetingLaw / meetingLaw_m () in M using I :=
  ⟪∀ w θ κ, Formula.satisfies_isOmega_iff(w) → hartogs_sat_l(θ,w) →
    (Formula.satisfies_isCardinal_iff(κ) ∧ w ∈ κ) → HasMeeting(w,θ,κ)⟫

end

def meeting : Sentence := ⟨meetingLaw_m,meetingLaw_m_freeClosed⟩

theoremₛ meeting_iff (Z : M.Models ZF) :
    M.SatisfiesSentence meeting ↔ MeetingLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed meeting f).symm.trans
    (meetingLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w X Y B : M.Domain}

theoremₛ hit_of_piece (small : M.CardinalLessOrEqual I Y w)
    (bx : M.MemberSubset B X) (by' : M.MemberSubset B Y)
    (large : M.CardinalLessOrEqual I w B) : Hit I w Y X := by
  obtainₛ U, cut := ⟪x ∈ Y | x ∈ X⟫ via Z
  have uy : M.MemberSubset U Y := fun x m => ((cut x).mp m).1
  have bu : M.MemberSubset B U := fun x m => (cut x).mpr ⟨by' x m,bx x m⟩
  exact ⟨U,cut,ZF.equinumerous_of_cardinalLessOrEqual Z I
    (transLE C (subset_le C uy) small) (transLE C large (subset_le C bu))⟩

theoremₛ meeting_of_countable (law : CountableLaw I) : MeetingLaw I := by
  intro w θ κ hw next ck
  obtain_dep ⟨P,size,small,cov⟩ := bounded_family C law hw ck
  obtainₛ Q, cut := ⟪Y ∈ P | Formula.satisfies_equinumerous_iff(Y,w)⟫ via Z using I
  have qp : M.MemberSubset Q P := fun y m => ((cut y).mp m).1
  refine ⟨Q,transLE C (subset_le C qp) size,?_,?_⟩
  · intro Y yq
    obtain ⟨yp,eq⟩ := (cut Y).mp yq
    exact ⟨(small Y yp).1,eq⟩
  intro X xk ex
  have large : ¬ M.CardinalLessOrEqual I X w := by
    intro xw
    have tw := transLE C (equi_le C (ex.symm Z I)) xw
    exact KP.mem_irrefl_d k θ ((next.2 θ next.1).mpr tw)
  obtain_dep ⟨a,ax,B,bx,ba,eq⟩ := first_piece C ck.1.1 (hw.isOrdinal k) xk large
  obtain_dep ⟨Y,yp,by'⟩ := cov a (xk a ax) B ba (equi_le C eq)
  have low := equi_le C (eq.symm Z I)
  have high := (small Y yp).2
  have ey := ZF.equinumerous_of_cardinalLessOrEqual Z I high
    (transLE C low (subset_le C by'))
  exact ⟨Y,(cut Y).mpr ⟨yp,ey⟩,hit_of_piece C high bx by' low⟩

end

theoremₛ countable_meeting_derives :
    Derives ZFC (implication countableFormula meeting) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  rw [implication_iff,countable_iff (ZFC.models_zf_l C),meeting_iff (ZFC.models_zf_l C)]
  exact meeting_of_countable C

theoremₛ inclusion_meeting_derives : Derives ZFC (implication inclusion meeting) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  rw [implication_iff,inclusion_iff_models (ZFC.models_zf_l C),meeting_iff (ZFC.models_zf_l C)]
  exact fun h => meeting_of_countable C (countable_of_inclusion (ZFC.models_zf_l C) h)

theoremₛ meeting_derives : Derives noMeasurableTheory meeting := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C,_⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C countable_meeting_derives)
    (FirstOrderSemantics.sound_l h countable_derives)

theoremₛ meeting_failure_derives :
    Derives ZFC (implication (negated meeting) innerMeasurable) :=
  lowerBound meeting_derives

end InfinitaryCombinatorics.DoddJensen.Guessing
