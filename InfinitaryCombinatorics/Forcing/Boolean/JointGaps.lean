import InfinitaryCombinatorics.Forcing.Boolean.BaireValues
import InfinitaryCombinatorics.Forcing.Boolean.Continuum
import InfinitaryCombinatorics.Forcing.RandomSeparation
import InfinitaryCombinatorics.Forcing.CohenSeparation

/-! Joint separations. Within each sentence all families live in the
same universe and the power set contains all internal subsets of omega. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal Invariants

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

/-- 𝔟, 𝔡 and 𝔰 are each strictly below 𝔯 and the continuum. -/
set_predicate RandomGaps_d / randomGaps_m () bound in M using I :=
  ⟪∃ w P A D S, Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    unbounded_sat_l(w,A) ∧ dominating_sat_l(w,D) ∧ splitting_sat_l(w,S) ∧
    small_sat_l(w,P,A) ∧ small_sat_l(w,P,D) ∧ small_sat_l(w,P,S)⟫

/-- Both 𝔟 and 𝔰 are strictly below each of 𝔡, 𝔯 and the continuum. -/
set_predicate CohenGaps_d / cohenGaps_m () bound in M using I :=
  ⟪∃ w P A S, Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    unbounded_sat_l(w,A) ∧ splitting_sat_l(w,S) ∧ small_sat_l(w,P,A) ∧ small_sat_l(w,P,S) ∧
    belowDom_sat_l(w,A) ∧ belowDom_sat_l(w,S)⟫

end

def randomGaps : Sentence := ⟨randomGaps_m,randomGaps_m_freeClosed⟩
def cohenGaps : Sentence := ⟨cohenGaps_m,cohenGaps_m_freeClosed⟩

variable {β δ σ ρ : Cardinal}

theorem random_gaps_top (br : β < ρ) (dr : δ < ρ) (sr : σ < ρ)
    (b : BoundingValue PartitionName PartitionName (leStar (B := B)) β)
    (d : DominatingValue PartitionName PartitionName (leStar (B := B)) δ)
    (s : DominatingValue InfiniteName (fun _ => True) (splits (B := B)) σ)
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) ρ) :
    sentence B randomGaps = ⊤ := by
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨_,a,ha,ua⟩ := U.unbounded_family b
  obtain ⟨_,g,hg,dg⟩ := U.dominating_family d
  obtain ⟨_,t,ht,st⟩ := U.splitting_family s
  obtain ⟨P,hP⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  have small {A} := @small_of_below_reaping U.model U.pairs U.models_zfc (U.proj naturals) P A
    U.omega_name hP
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (randomGaps_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,P,_,_,_,U.omega_name,hP,ua,dg,st,small (U.below_reaping r a (ha.trans_lt br)),
     small (U.below_reaping r g (hg.trans_lt dr)),small (U.below_reaping r t (ht.trans_lt sr))⟩

theorem cohen_gaps_top (br : β < ρ) (bd : β < δ) (sr : σ < ρ) (sd : σ < δ)
    (b : BoundingValue PartitionName PartitionName (leStar (B := B)) β)
    (d : DominatingValue PartitionName PartitionName (leStar (B := B)) δ)
    (s : DominatingValue InfiniteName (fun _ => True) (splits (B := B)) σ)
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) ρ) :
    sentence B cohenGaps = ⊤ := by
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨_,a,ha,ua⟩ := U.unbounded_family b
  obtain ⟨_,t,ht,st⟩ := U.splitting_family s
  obtain ⟨P,hP⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  have small {A} := @small_of_below_reaping U.model U.pairs U.models_zfc (U.proj naturals) P A
    U.omega_name hP
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (cohenGaps_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,P,_,_,U.omega_name,hP,ua,st,small (U.below_reaping r a (ha.trans_lt br)),
      small (U.below_reaping r t (ht.trans_lt sr)), U.below_dom d a (ha.trans_lt bd),
      U.below_dom d t (ht.trans_lt sd)⟩

theorem random_joint :
    Consistent (YesMetaZFC.SetTheory.Theory.insert randomGaps ZFC) := by
  obtain ⟨I,size,lt,nt,_,_,_,b,d,s,r⟩ := Random.Product.separation
  have sr : ℵ₁ < #I := aleph_one_le_continuum.trans_lt ((cantor _).trans_eq size.symm)
  exact zfc_consistent_insert ((random_gaps_top (bounding_le_dominating.trans_lt lt)
    lt sr b d s r).trans_ne top_ne_bot)

theorem cohen_joint :
    Consistent (YesMetaZFC.SetTheory.Theory.insert cohenGaps ZFC) := by
  obtain ⟨I,_,lt,nt,_,_,_,b,d,s,r⟩ := Cohen.separation
  exact zfc_consistent_insert ((cohen_gaps_top lt lt lt lt b d s r).trans_ne top_ne_bot)

end InfinitaryCombinatorics.Forcing.Boolean
