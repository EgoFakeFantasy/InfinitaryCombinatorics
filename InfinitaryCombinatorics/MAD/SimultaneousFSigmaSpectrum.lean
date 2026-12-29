import InfinitaryCombinatorics.Bridges.TopologyByExample.MAD
import InfinitaryCombinatorics.MAD.Abundance
import InfinitaryCombinatorics.MAD.FrechetFSigma
import InfinitaryCombinatorics.MAD.SimultaneousFSigma

/-!
# Exact sizes of the positive subfamilies

Localizing Fin to the union of a nonempty finite subfamily singles out
exactly those members. Thus finite positive subfamilies are unavoidable
even for a family meeting all Fσ refinement requests.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal
open PcfProject.Ideal (finiteSet)
variable {A F : Set (Set ℕ)}

theorem finite_active_realization (ha : ADFamily A)
    (sub : F ⊆ A) (fin : F.Finite) (ne : F.Nonempty) :
    ∃ J : SetIdeal ℕ, Admissible J ∧ FSigma J ∧ {a ∈ A | Positive J a} = F := by
  obtain ⟨b,hb⟩ := ne
  refine ⟨(finiteSet ℕ).localize (· ∈ ⋃₀ F),⟨?_,?_⟩,finiteSet_localize_fsigma _,?_⟩
  · intro small
    exact ha.1 b (sub hb) ((show {n : ℕ | True ∧ n ∈ ⋃₀ F}.Finite from small).subset
      fun _ h => ⟨trivial,b,hb,h⟩)
  · intro n
    exact (finite_singleton n).subset fun _ h => h.1
  ext a
  change (a ∈ A ∧ (a ∩ ⋃₀ F).Infinite) ↔ a ∈ F
  constructor
  · rintro ⟨hm,hi⟩
    by_contra out
    exact hi (TBE.MADSlicing.finite_inter_sUnion (TBE.ad_iff.mpr ha) fin sub hm out)
  intro hm
  exact ⟨sub hm,(ha.1 a (sub hm)).mono fun _ h => ⟨h,a,hm,h⟩⟩

theorem SimultaneousFSigma.active_card_iff (h : SimultaneousFSigma A) (κ : Cardinal.{0}) :
    (∃ J : SetIdeal ℕ, Admissible J ∧ FSigma J ∧ #{a ∈ A | Positive J a} = κ) ↔
      (0 < κ ∧ κ < ℵ₀) ∨ κ = 𝔠 := by
  constructor
  · rintro ⟨J,hj,hf,rfl⟩
    rcases {a ∈ A | Positive J a}.finite_or_infinite with fin | inf
    · obtain ⟨a,ha,_⟩ := (h.maximal hj hf).2 univ hj.1
      exact Or.inl ⟨pos_iff_ne_zero.mpr (mk_ne_zero_iff.mpr ⟨⟨a,ha⟩⟩),
        mk_set_lt_aleph0_iff.mpr fin⟩
    exact Or.inr ((h.complete hj hf inf).card hj)
  rintro (⟨pos,small⟩ | rfl)
  · obtain ⟨F,sub,eq⟩ := le_mk_iff_exists_subset.mp
      ((small.le.trans aleph0_le_continuum).trans_eq h.ordinary.card.symm)
    obtain ⟨a⟩ := mk_ne_zero_iff.mp (show #F ≠ 0 from (pos.trans_eq eq.symm).ne')
    obtain ⟨J,hj,hf,active⟩ := finite_active_realization h.1.2 sub
      (mk_set_lt_aleph0_iff.mp (eq.trans_lt small)) ⟨a.val,a.property⟩
    exact ⟨J,hj,hf,by rw [active,eq]⟩
  have eq : {a ∈ A | Positive (finiteSet ℕ) a} = A :=
    Set.Subset.antisymm (sep_subset _ _) fun a ha => ⟨ha,h.1.2.1 a ha⟩
  exact ⟨finiteSet ℕ,⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩,
    finiteSet_presentation.fsigma,by rw [eq,h.ordinary.card]⟩

end InfinitaryCombinatorics.MADTheory
