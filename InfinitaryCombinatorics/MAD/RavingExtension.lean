import InfinitaryCombinatorics.MAD.RavingPacking
import InfinitaryCombinatorics.MAD.Abundance

/-!
# Raving extensions under CH

Apply the countable local packing argument at every stage. Bookkeep
sequences of sets of finite blocks, not arbitrary subsets of the power
set. The packed version also gives complete separability. We do not
replace CH by 𝔭=𝔠 or claim the parametrized diamond theorem.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants

variable {A : Set (Set ℕ)}

def RavingPacked (A : Set (Set ℕ)) : Prop :=
  ∀ X, UniversalGamma (generatedIdeal A) X → Packed A X

theorem RavingPacked.raving (h : RavingPacked A) : Raving (generatedIdeal A) :=
  fun X hx => packed_small (h X hx)

/-- Singleton rows escaping the first n points exclude a response
consisting of a mere finite error. -/
theorem RavingPacked.separable (h : RavingPacked A) (ha : R0.AlmostDisjoint A) :
    CompletelySeparable A := by
  refine ⟨ha,fun s hs => ?_⟩
  let X (n : ℕ) := (fun x : ℕ => ({x} : Set ℕ)) '' (s \ Iic n)
  have test : UniversalGamma (generatedIdeal A) X := by
    constructor
    · rintro _ _ ⟨x,_,rfl⟩
      exact finite_singleton x
    intro b hb
    apply finite_empty.subset
    intro n bad
    have avoid : ¬ s ⊆ b ∪ Iic n :=
      fun he => hs ((InIdeal.union hb (inIdeal_of_finite A (finite_Iic _))).mono he)
    obtain ⟨x,hx,nm⟩ := not_subset.mp avoid
    exact (bad ⟨{x},mem_image_of_mem _ ⟨hx,fun h' => nm (Or.inr h')⟩,
      disjoint_singleton_left.mpr (fun h' => nm (Or.inl h'))⟩).elim
  obtain ⟨b,sub,mem,hit⟩ := h X test
  have le : b ⊆ s := by
    intro x hx
    obtain ⟨_,_,⟨y,hy,rfl⟩,rfl⟩ := mem_iUnion.mp (sub hx)
    exact hy.1
  rcases mem with fin | good
  · obtain ⟨k,hk⟩ := fin.bddAbove
    obtain ⟨l,hl⟩ := hit.bddAbove
    let m := max k l + 1
    have lt : l < m := Nat.lt_succ_of_le (le_max_right _ _)
    have get : ∃ s ∈ X m, s ⊆ b := by_contra fun bad => lt.not_ge (hl bad)
    obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := get
    exact (hx.2 ((hk (he (mem_singleton _))).trans
      ((le_max_left _ l).trans (Nat.le_succ _)))).elim
  exact ⟨b,good,le⟩

/-- Code all possible rows of finite sets, including the empty row
and rows containing the empty block. -/
def blockRows (Y : ℕ → Set (Finset ℕ)) (n : ℕ) : Set (Set ℕ) :=
  (fun s : Finset ℕ => (s : Set ℕ)) '' Y n

theorem blockRows_of_gamma {X : ℕ → Set (Set ℕ)}
    (hx : UniversalGamma (generatedIdeal A) X) :
    ∃ Y, blockRows Y = X := by
  refine ⟨fun n => {s | (s : Set ℕ) ∈ X n},?_⟩
  funext n
  exact Subset.antisymm (image_subset_iff.mpr fun _ h => h) fun _ hm =>
    ⟨(hx.1 n _ hm).toFinset,by simpa using hm,(hx.1 n _ hm).coe_toFinset⟩

/-- CH suffices for an arbitrary prescribed countably infinite AD
seed and for the same output to have both properties. -/
theorem raving_extension_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (ha : R0.AlmostDisjoint A)
    (hc : A.Countable) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ CompletelySeparable D ∧
      Raving (generatedIdeal D) ∧ RavingPacked D := by
  have ht : #(ℕ → Set (Finset ℕ)) ≤ 𝔠 := by
    simp only [mk_arrow,lift_id,mk_set,mk_finset_of_infinite,mk_nat,two_power_aleph0,
      continuum_power_aleph0,le_refl]
  have small := (le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum
  obtain ⟨D,sub,hd,hit⟩ := run_ad ht (fun Y D =>
    UniversalGamma (generatedIdeal D) (blockRows Y) → Packed D (blockRows Y)) ha small
    (fun Y B hb hB => gamma_step (blockRows Y) B hb
      (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (hB.trans_eq ch))))
  have r : RavingPacked D := by
    intro X hx
    obtain ⟨Y,rfl⟩ := blockRows_of_gamma hx
    exact hit Y hx
  have sep := r.separable hd
  exact ⟨D,sub,sep.mad,sep.card,sep,r.raving,r⟩

end InfinitaryCombinatorics.MADTheory
