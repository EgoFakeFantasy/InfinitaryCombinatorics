import Formalizations.MeetingMADNegativeInner.NativeRandomDestruction
import WeakSentence

/-! The actual random-indestructibility negation, written as a literal
forcing assertion for positive measurable representatives. Every
positive condition forces the ground MAD to cease being maximal. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate RandomMadDestroyed_d / randomMadDestroyed_m (w A) in M using I :=
  ⟪¬madFamily_sat_l(w,A)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NoRandomIndestructibleMad_d / noRandomIndestructibleMad_m () bound in M using I :=
  ⟪∀ w P C R A d a, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isPowerSet_iff(P,w) → nativeRandomPoset_sat_l(w,P,C,R) →
    madFamily_sat_l(w,A) → check_sat_l(P,w,d) → check_sat_l(P,A,a) →
    force_all_anchor_sat_l[⟨randomMadDestroyed_m (.bound 1) .newest,
      randomMadDestroyed_m_freeClosed _ _ rfl rfl⟩] (rowₛ[a,d] , C,R,C)⟫

noncomputable def noRandomIndestructibleMadSentence : Sentence :=
  ⟨noRandomIndestructibleMad_m,noRandomIndestructibleMad_m_freeClosed⟩

include Z in
/-- Close the forcing truth assertion in each actual countable
model. The generic real and destruction are provided by the genuine
positive-measurable-set poset, not an abstract random oracle. -/
theorem no_random_mad_in_countable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hfixed : M.SatisfiesSentence fixedDyadicAllMadSentence) :
    M.SatisfiesSentence noRandomIndestructibleMadSentence := by
  obtain ⟨w₀,K,W,hw₀,grid,all⟩ := (fixed_dyadic_sentence_iff Z).mp hfixed
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (noRandomIndestructibleMad_sat_l pairs Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro w P C R A d a hw power pos mad cd ca p hp nz
  have eq := Structure.IsOmega.eq_l Z.1 hw₀ hw
  subst w₀
  obtain ⟨F,red⟩ := all A mad
  have ord := native_random_order Z hw power pos
  have nd := check_name_l M (check_range_l M zf) ord.2.1 cd
  have na := check_name_l M (check_range_l M zf) ord.2.1 ca
  apply forces_countable_l ord.1 zf enum onto
    (randomMadDestroyed_m (.bound 1) .newest) (randomMadDestroyed_m_freeClosed _ _ rfl rfl)
    (⟨Surface.sp_cons a (Surface.sp_cons d Fin.elim0),fun _ => C⟩ : Env M 2)
    (Fin.cases na (Fin.cases nd (fun i => Fin.elim0 i))) hp nz
  intro G gen _ ξ val
  obtain_dep ⟨e,_,chk,noMad⟩ := native_random_destroys_dyadic Z hw power grid mad red pos gen
  have ew : ξ.bound 1 = e w := qval_unique_l (val 1) (chk w d cd)
  have ea : ξ.bound 0 = e A := qval_unique_l (val 0) (chk A a ca)
  let ez := preserves_zfc_l ord.1 Z gen
  apply (randomMadDestroyed_sat_l (pairing ez) ez.1 ξ (.bound 1) .newest).mpr
  change ¬MadFamily_d (pairing ez) (ξ.bound 1) (ξ.bound 0)
  rw [ew,ea]
  exact noMad

include Z in
/-- The implication holds even for arbitrary, externally ill-founded
or uncountable structures. Only the two closed ground sentences are
reflected to a countable model; no generic filter is reflected. -/
theorem fixed_dyadic_implies_no_random_indestructible_mad
    (hfixed : M.SatisfiesSentence fixedDyadicAllMadSentence) :
    M.SatisfiesSentence noRandomIndestructibleMadSentence := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  let η₀ : Env M 0 := ⟨Fin.elim0,f⟩
  obtain_dep ⟨N,_,theory,η,agree,enum,onto⟩ :=
    FirstOrderSemantics.countable_env_l M Z.1 η₀
  have nz := (theory ZFC).mpr Z
  rw [Structure.satisfiesSentence_iff] at hfixed
  have fixedAt : Formula.satisfies η fixedDyadicAllMadSentence.formula :=
    (agree _ fixedDyadicAllMadSentence.freeClosed).mp (hfixed f)
  have hf : N.SatisfiesSentence fixedDyadicAllMadSentence := by
    rw [Structure.satisfiesSentence_iff]
    intro f'
    exact (Formula.closed_env_l fixedDyadicAllMadSentence.formula fixedDyadicAllMadSentence.freeClosed
      (funext fun i => Fin.elim0 i)).mp fixedAt
  have hn := no_random_mad_in_countable nz enum onto hf
  rw [Structure.satisfiesSentence_iff] at hn
  have targetAt := hn η.free
  apply (agree _ noRandomIndestructibleMadSentence.freeClosed).mpr
  exact (Formula.closed_env_l noRandomIndestructibleMadSentence.formula noRandomIndestructibleMadSentence.freeClosed
    (funext fun i => Fin.elim0 i)).mp targetAt

theorem no_random_indestructible_mad_no_inner_measurable_consistency (hcon : Consistent ZFC) :
    Consistent (fun s => ZFC s ∨ s = noRandomIndestructibleMadSentence ∨ s = noTransitiveZfcInLSentence) := by
  obtain ⟨N,C,hfixed,_,hno,_⟩ := exists_negative_mad_no_inner_measurable_model_of_consistency hcon
  exact joint_consistency_of_model C _ (fixed_dyadic_implies_no_random_indestructible_mad C hfixed) hno

#print axioms no_random_mad_in_countable
#print axioms fixed_dyadic_implies_no_random_indestructible_mad
#print axioms no_random_indestructible_mad_no_inner_measurable_consistency
end Formalizations.MeetingMADNegativeInner