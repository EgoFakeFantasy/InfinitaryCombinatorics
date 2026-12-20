import InfinitaryCombinatorics.InnerModel.StarThresholds

/-! # Tsaban's separation as two implications of closed sentences

The necessity of 𝔟 < 𝔡 is absolute ZFC. For sufficiency only the
support bound at 𝔟 is used. The family is constructed by binary prefixes
inside the model, with no assumption of an existing AD family.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.Ideal

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate SmallerBD / smallerBD_m () in M using I :=
  ⟪∃ w N b d, Formula.satisfies_isOmega_iff(w) ∧
    Formula.satisfies_isFunctionSpace_iff(N,w,w) ∧
    Formula.satisfies_isCardinal_iff(b) ∧ Ev_b_d(w,N,b) ∧
    Formula.satisfies_isCardinal_iff(d) ∧ Ev_d_d(w,N,d) ∧ b ∈ d⟫

set_predicate Separated / separated_m () in M using I :=
  ⟪∃ w N D κ R z, Formula.satisfies_isOmega_iff(w) ∧
    Formula.satisfies_isFunctionSpace_iff(N,w,w) ∧ Formula.satisfies_isPowerSet_iff(D,w) ∧
    Formula.satisfies_isInfiniteCardinal_iff(w,κ) ∧ AdSeq(w,D,κ,R) ∧ z ∈ w ∧
    StarRows(w,N,κ,R,z,z) ∧ ¬ StarRows(w,N,κ,R,w,w)⟫

end

def bdSentence : Sentence := ⟨smallerBD_m, smallerBD_m_freeClosed⟩
def separatedSentence : Sentence := ⟨separated_m, separated_m_freeClosed⟩

theoremₛ bd_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence bdSentence ↔ SmallerBD (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed bdSentence f).symm.trans
    (smallerBD_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ separated_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence separatedSentence ↔ Separated (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed separatedSentence f).symm.trans
    (separated_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theoremₛ separationNecessity (sep : Separated I) : SmallerBD I := by
  obtain_dep ⟨w, N, D, κ, R, z, hw, sp, _, inf, ad, zw, yes, no⟩ := sep
  obtain_dep ⟨b, bc, hb⟩ := ev_b_exists_l I C hw sp
  obtain_dep ⟨d, dc, hd⟩ := ev_d_exists_l I C hw sp
  have kd := (menger_iff_d C hw sp dc hd inf.1 ad zw (s := z) (fun bad => (bad zw).elim)).mp yes
  refine ⟨w, N, b, d, hw, sp, bc, hb, dc, hd, ?_⟩
  rcases KP.ordinal_trichotomy_l K bc.1 inf.1.1 with eq | bk | kb
  · exact eq.symm ▸ kd
  · exact dc.1.transitive κ kd b bk
  exact (no (smallHurewicz C hw sp ad inf.1.1 hb kb (KP.mem_irrefl_d K w))).elim

theoremₛ separationSufficiency (law : InclusionLaw I) (gap : SmallerBD I) : Separated I := by
  obtain_dep ⟨w, N, b, d, hw, sp, bc, hb, dc, hd, bd⟩ := gap
  have wb := ev_b_gt_omega_l I Z hw sp bc.1 hb
  have reg := ev_b_regular_l I C hw sp bc hb
  have cov := supportAtOmega C law hw ⟨bc, wb⟩ reg wb
  obtainₛ D, power := ⟪𝒫(w)⟫ via Z
  obtain_dep ⟨c, card⟩ := ZFC.cardinal_rep_l I C D
  obtain_dep ⟨_, dc'⟩ := ev_d_le_continuum_l I Z hw sp power card dc hd
  obtain_dep ⟨_, ec⟩ := card.2
  obtainₛ _, inc := ⟪b ↪ d⟫ using I via (dc.1.transitive b bd)
  obtain_dep ⟨_, bc'⟩ := ZF.exists_compositionInjection Z I inc dc'
  have size := ZF.exists_compositionInjection Z I bc' ec.1
  have iw : Sp_inf_d I w w :=
    ⟨fun _ h => h, fun ⟨n, nw, le⟩ => ZF.omega_not_le_finite_l I Z hw n nw le⟩
  obtain_dep ⟨R, fn, rows, orth⟩ := fe_binary_ad_l I Z hw power iw size
  have ad : AdSeq I w D b R := ⟨fn, fun i A e => (rows i A e).1, orth⟩
  obtain_dep ⟨z, _, zw⟩ := hw.1.1
  exact ⟨w, N, D, b, R, z, hw, sp, power,
    ⟨bc, ZF.exists_inclusionInjection Z I (bc.1.transitive w wb)⟩, ad, zw,
    smallMenger C hw sp ad bc.1 hd bd zw,
    notHurewicz C hw ⟨bc, wb⟩ sp ad (fun _ => cov) hb (fun _ h => h) (KP.mem_irrefl_d K w)⟩

end

theoremₛ separation_bd_derives :
    Derives ZFC (implication separatedSentence bdSentence) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, separated_iff_models Z, bd_iff_models Z]
  exact separationNecessity C

theoremₛ inclusion_separation_derives :
    Derives ZFC (implication inclusion (implication bdSentence separatedSentence)) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, implication_iff, inclusion_iff_models Z, bd_iff_models Z, separated_iff_models Z]
  exact separationSufficiency C

theoremₛ bd_separation_derives :
    Derives noMeasurableTheory (implication bdSentence separatedSentence) := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro M h
  obtain_dep ⟨C, _⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C inclusion_separation_derives)
    (FirstOrderSemantics.sound_l h inclusion_derives)

theoremₛ separation_failure_derives :
    Derives ZFC (implication (negated (implication bdSentence separatedSentence)) innerMeasurable) :=
  lowerBound bd_separation_derives

end InfinitaryCombinatorics.DoddJensen
