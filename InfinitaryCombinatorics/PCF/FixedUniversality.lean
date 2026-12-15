import InfinitaryCombinatorics.PCF.CountableDomination
import InfinitaryCombinatorics.PCF.FixedReduction
import InfinitaryCombinatorics.PCF.FourthSuccessor

/-!
# The fixed-point covering test as a universal-family problem

One simultaneous sequence on the original product must serve all
the countably supported ultrafilters of true cofinality μ⁺.
Separate scales on those ultrafilters are not a solution.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {M μ : Cardinal.{u}}

/-- Only countable-cofinality aleph fixed points are tested. No
ambient progressivity, and no testing of full-support ultrafilters. -/
def FixedPointUniform (M : Cardinal.{u}) : Prop :=
  ∀ μ ≤ M, ℵ₀ < μ → μ.ord.cof = ℵ₀ → ℵ_ μ.ord = μ →
    ∀ (I : Type u) (a : I → Cardinal.{u}), #I ≤ μ → (∀ i, (a i).IsRegular) →
      (∀ i, ℵ₀ < a i) → (∀ i, a i < μ) →
      ∃ d : Point (Order.succ μ) → Section a, ∀ U : Ideal I, U.IsUltrafilterDual →
        (∃ S : Set I, #S ≤ ℵ₀ ∧ U.Eventually (· ∈ S)) →
        HasTrueCofinality (frame a U) (length (Order.succ μ)) → (frame a U).IsCofinalFamily d

namespace ShelahStrong
variable (h : ShelahStrong.{u})
include h

/-- Exact equivalence. For the reverse implication the variable
block sizes below μ are paid by well-founded induction, not
postulated in the fixed-point test. -/
theorem fixed_uniform_iff :
    FixedPointCovers M ↔ FixedPointUniform M := by
  constructor
  · intro hc μ hμ hm hf hfix I a _ hr ha hb
    have hs : μ.IsSingular := ⟨hm.le,(hf.trans_lt hm).ne⟩
    obtain ⟨P,hP,hb',he⟩ := strictCoverBound_succ_iff.mpr (hc μ hμ hm hf hfix)
    have ht : StrictCoverBound (Point μ) μ (Order.succ ℵ₀) 2 (Order.succ μ) :=
      ⟨P,hP,fun C hC => (Order.lt_succ_iff.mp (hb' C hC)).trans_lt hm,he⟩
    obtain ⟨D,hD,hd⟩ := ht.sparse_dominating hm.le hr
    obtain ⟨d,hd',_⟩ := hd.to_increasing hs hr hD
    refine ⟨d,?_⟩
    simpa only [Order.lt_succ_iff] using
      (h.sparseUniversal_iff hs hr hb (fun i => Order.succ_le_iff.mpr (ha i))
        (Order.succ_le_iff.mpr hm)).mp (hd'.universal hm.le hb)
  intro hu
  unfold FixedPointCovers
  intro μ
  induction μ using Cardinal.lt_wf.induction with
  | ind μ ih =>
    intro hμ hm hf hfix
    have hs : μ.IsSingular := ⟨hm.le,(hf.trans_lt hm).ne⟩
    have hω := Order.le_succ (ℵ₀ : Cardinal.{u})
    obtain ⟨I,a,hi,hr,ha,hb,_,hall⟩ := full_aleph_interval hfix hω
    have hp := hs.isSuccLimit.succ_lt hm
    obtain ⟨i,_⟩ := hall _ (isRegular_succ hω) (Order.lt_succ _)
      (hs.isSuccLimit.succ_lt hp)
    letI : Nonempty I := ⟨i⟩
    obtain ⟨d,hd⟩ := hu μ hμ hm hf hfix I a (hi.trans_eq (card_ord _))
      hr (fun i => hω.trans_lt (ha i)) hb
    have hd' : SparseUniversal a (Order.succ ℵ₀) μ d := by
      apply (h.sparseUniversal_iff hs hr hb (fun i => (ha i).le) hp.le).mpr
      simpa only [Order.lt_succ_iff] using hd
    haveI : Infinite (Point (Order.succ μ)) := aleph0_le_mk_iff.mp
      ((hm.le.trans (Order.le_succ _)).trans_eq (mk_ord_toType _).symm)
    obtain ⟨D,hD,hdom⟩ := hd'.dominating (aleph0_pos.trans hm) hr
    have hlow (ν : Cardinal.{u}) (hν : ν < μ) (_ : ν.IsSingular)
        (_ : ν.ord.cof ≤ ℵ₀) (hl : Order.succ ℵ₀ < ν) :
        StrictCoverBound (Point ν) ν (Order.succ ℵ₀) 2 (Order.succ ν) := by
      have hh := hω.trans_lt hl
      have hk : FixedPointCovers ν := fun η hη =>
        ih η (hη.trans_lt hν) (hη.trans (hν.le.trans hμ))
      have hc := h.countable_cover (hh.trans_eq (mk_ord_toType _).symm)
        (show FixedPointCovers #(Point ν) by rwa [mk_ord_toType])
      rw [mk_ord_toType] at hc
      obtain ⟨P,hP,hb',he⟩ := strictCoverBound_succ_iff.mpr hc
      exact ⟨P,hP,fun C hC => (Order.lt_succ_iff.mp (hb' C hC)).trans_lt hh,he⟩
    refine (sparse_domination_iff hs hr le_rfl hm ha (fun i => (hb i).le)
      (fun ν hν hl hh => hall _ hν hl (hh.lt_of_ne (fun e => hs.not_isRegular (e ▸ hν))))
      hlow).mp ⟨D,hD.trans_eq (mk_ord_toType _),hdom⟩

/-- Bounded form of the entire SSH single-block problem, with no
separate lower-cardinal cover hypotheses. -/
theorem uniform_reduction :
    FixedPointUniform M ↔ ∀ (Y : Type u) (ρ : Cardinal.{u}), ℵ₀ ≤ ρ → ρ < #Y →
      #Y ≤ M → Order.cof (FixedSets Y ρ) =
        if (#Y).ord.cof ≤ ρ then Order.succ #Y else #Y :=
  h.fixed_uniform_iff.symm.trans h.fixed_reduction

end ShelahStrong

end InfinitaryCombinatorics.PCF
