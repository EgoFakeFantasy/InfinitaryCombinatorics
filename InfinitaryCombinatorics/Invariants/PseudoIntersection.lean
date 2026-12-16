import InfinitaryCombinatorics.Invariants.Classical
import InfinitaryCombinatorics.Filters.Duality

/-! Pseudointersections and splitting. Orient each splitter toward a free
ultrafilter; the resulting family is centered but has no pseudointersection. -/
namespace InfinitaryCombinatorics.Invariants
open Set Cardinal

def PseudoIntersection (A : Set (Set ℕ)) (p : Set ℕ) : Prop :=
  p.Infinite ∧ ∀ a ∈ A, AlmostSubset p a

def PseudoWitness (A : Set (Set ℕ)) : Prop :=
  R0.Centered A ∧ ¬ ∃ p, PseudoIntersection A p

noncomputable def pseudoIntersectionNumber : Cardinal := minimumSize PseudoWitness

theorem countable_centered_pseudo {A : Set (Set ℕ)} (hc : A.Countable) (ha : R0.Centered A) :
    ∃ p, PseudoIntersection A p := by
  classical
  by_cases he : A.Nonempty
  · obtain ⟨f, hf⟩ := hc.exists_eq_range he
    let Y (n : ℕ) := ⋂ a ∈ f '' Iic n, a
    have hi (n) : (Y n).Infinite :=
      ha _ (by rw [hf]; exact image_subset_range _ _)
        ((show (Iic n).Finite from finite_le_nat n).image f) (show (f '' Iic n).Nonempty from ⟨f n, n, Set.mem_Iic.mpr le_rfl, rfl⟩)
    let g := risingSelector Y hi
    refine ⟨range g, infinite_range_of_injective (risingSelector_strictMono Y hi).injective, ?_⟩
    intro a hm
    rw [hf] at hm
    obtain ⟨n,rfl⟩ := hm
    apply ((finite_lt_nat n).image g).subset
    rintro _ ⟨⟨m,rfl⟩,hn⟩
    refine ⟨m, ?_, rfl⟩
    by_contra h
    exact hn (mem_iInter₂.mp (risingSelector_mem Y hi m) (f n)
      (mem_image_of_mem _ (Set.mem_Iic.mpr (Nat.le_of_not_gt (show ¬ m < n from h)))))
  · exact ⟨univ, infinite_univ, fun a hm => (he ⟨a,hm⟩).elim⟩

theorem pseudo_of_splitting {S : Set (Set ℕ)} (hs : R0.Splitting S) :
    ∃ A, PseudoWitness A ∧ #A ≤ #S := by
  classical
  obtain ⟨J, hu, hfin⟩ := PcfProject.exists_ultrafilterDual_ideal_extending
    (PcfProject.Ideal.finiteSet ℕ) PcfProject.Ideal.finiteSet_isProper
  have orient (s : Set ℕ) : ∃ t : Set ℕ, J.Eventually (· ∈ t) ∧ (t = s ∨ t = sᶜ) := by
    rcases hu.eventually_or_eventually_not (· ∈ s) with h | h
    · exact ⟨s,h,Or.inl rfl⟩
    · exact ⟨sᶜ,h,Or.inr rfl⟩
  choose f hf ho using orient
  refine ⟨f '' S, ⟨?_, ?_⟩, mk_image_le⟩
  · intro F hF hfinite hne
    clear hne
    have hall : J.Eventually (fun x => ∀ a ∈ F, x ∈ a) := by
      induction F, hfinite using Set.Finite.induction_on with
      | empty => exact J.eventually_of_forall (by simp)
      | @insert a F _ _ ih =>
        obtain ⟨s,_,rfl⟩ := hF (mem_insert a F)
        apply J.eventually_mono (J.eventually_and (hf s) (ih (fun _ h => hF (mem_insert_of_mem _ h))))
        intro x hx b hb
        rcases mem_insert_iff.mp hb with rfl | hb
        · exact hx.1
        · exact hx.2 b hb
    intro hsmall
    apply hu.not_small_and_compl_small (fun x => ∀ a ∈ F, x ∈ a)
    exact ⟨hfin _ (hsmall.subset (fun _ h => mem_iInter₂.mpr h)), hall⟩
  · rintro ⟨p,hp,hsub⟩
    obtain ⟨s, hm, hsplit⟩ := hs p hp
    have h := hsub (f s) (mem_image_of_mem _ hm)
    rcases ho s with he | he
    · rw [he] at h
      exact hsplit.2 h
    · rw [he] at h
      exact hsplit.1 (h.subset (fun _ hx => ⟨hx.1, fun hn => hn hx.2⟩))

theorem pseudo_bounds :
    ℵ₁ ≤ pseudoIntersectionNumber ∧ pseudoIntersectionNumber ≤ R0.splittingNumber := by
  obtain ⟨S, hs, he⟩ := R0.exists_minimal_splitting
  obtain ⟨A, ha, hle⟩ := pseudo_of_splitting hs
  refine ⟨aleph_one_le_iff.mpr ?_, (minimumSize_le ha).trans (hle.trans he.le)⟩
  obtain ⟨B, hb, heq⟩ := minimumSize_attained (P := PseudoWitness) ⟨A,ha⟩
  change ℵ₀ < minimumSize PseudoWitness
  rw [← heq]
  exact lt_of_not_ge fun h =>
    hb.2 (countable_centered_pseudo (le_aleph0_iff_set_countable.mp h) hb.1)

end InfinitaryCombinatorics.Invariants
