import InfinitaryCombinatorics.MAD.PairSeparators
import InfinitaryCombinatorics.MAD.BranchFans

/-!
# A weakly tight MAD which is not ⁺-Ramsey

O. Guzmán, *There is a ⁺-Ramsey MAD family*, Proposition 34.
To make the stage choice it suffices to maintain orthogonality to
all branches. We use the ordered-pair separator lemma instead of
requiring each chosen member to be a tree antichain.
-/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal

namespace BranchFans

/-- Countably many old members can be adjoined to all the branches
without losing countable separation of ordered pairs. -/
theorem pair_sep {A : Set (Set ℕ)} (ha : A.Countable) (h : ADFamily (A ∪ branches)) :
    PairSeparators (A ∪ branches) := by
  let tests := (A ∪ (fun s : Set ℕ => sᶜ) '' A) ∪ range cone
  have tc : tests.Countable := (ha.union (ha.image (fun s : Set ℕ => sᶜ))).union (countable_range cone)
  obtain ⟨D,he⟩ := tc.exists_eq_range ((range_nonempty cone).mono subset_union_right)
  refine ⟨D,fun a ham b hbm ne => ?_⟩
  have aux (t) (ht : t ∈ tests) (ha : AlmostSubset a t) (hb : (b ∩ t).Finite) :
      ∃ i, AlmostSubset a (D i) ∧ (b ∩ D i).Finite := by
    rw [he] at ht
    obtain ⟨i,rfl⟩ := ht
    exact ⟨i,ha,hb⟩
  have hba := h.2 b hbm a ham ne.symm
  rcases ham with ha|ha
  · exact aux a (Or.inl (Or.inl ha)) (by simp [AlmostSubset]) hba
  rcases hbm with hb|hb
  · refine aux bᶜ (Or.inl (Or.inr ⟨b,hb,rfl⟩)) ?_ (by simp)
    simpa [AlmostSubset,inter_comm] using hba
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  have hex : ∃ n, ¬ (cone (Forcing.MadMiller.path x n) ∩
      cone (Forcing.MadMiller.path y n)).Nonempty := by
    by_contra hn
    exact ne (congrArg ray (same_ray fun n => not_not.mp (fun h => hn ⟨n,h⟩)))
  obtain ⟨n,hn⟩ := hex
  refine aux _ (Or.inr (mem_range_self _)) (ray_cone x n) ((ray_cone y n).subset ?_)
  intro k hk
  exact ⟨hk.1,fun h => hn ⟨k,hk.2,h⟩⟩

private def pay (Y : ℕ → Set ℕ) (D : Set (Set ℕ)) : Prop :=
  (∀ n, ¬ InIdeal (D ∪ branches) (Y n)) →
    ∃ b ∈ D, {n | (Y n ∩ b).Infinite}.Infinite

private theorem choose_row (Y : ℕ → Set ℕ) (B : Set (Set ℕ))
    (hc : B.Countable) (ha : ADFamily (B ∪ branches)) :
    (∀ D, B ⊆ D → pay Y D) ∨
      ∃ s ∈ Orthogonal (B ∪ branches), s.Infinite ∧
        ∀ D, insert s B ⊆ D → pay Y D := by
  by_cases pre : ∀ n, ¬ InIdeal (B ∪ branches) (Y n)
  · obtain ⟨s,ho,hit⟩ := (pair_sep hc ha).hits Y pre
    obtain ⟨n,hn⟩ := hit.nonempty
    exact Or.inr ⟨s,ho,hn.mono inter_subset_right,
      fun _ sub _ => ⟨s,sub (mem_insert _ _),hit⟩⟩
  left
  intro D sub hy
  apply False.elim
  apply pre
  intro n hn
  obtain ⟨F,fin,hf,cov⟩ := hn
  exact hy n ⟨F,fin,hf.trans (union_subset_union sub Subset.rfl),cov⟩

end BranchFans

open BranchFans in
/-- The old member witnessing weak tightness can be taken from the
additional family, without needing a finite union of branches. -/
theorem BranchFans.weakly_tight_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ WeaklyTight A ∧ seed ⊆ A ∧ branches ⊆ A := by
  have ht : #(ℕ → Set ℕ) ≤ 𝔠 := by
    simp only [mk_arrow,lift_id,mk_set,mk_nat,two_power_aleph0,continuum_power_aleph0]
    exact le_rfl
  obtain ⟨D,hD,hd,hit⟩ := run_ch ch ht pay (fun Y B _ hc ha => choose_row Y B hc ha)
  have hw : WeaklyTight (D ∪ branches) := by
    refine ⟨hd,fun Y hy => ?_⟩
    obtain ⟨s,hs,hi⟩ := hit Y hy
    exact ⟨s,inIdeal_of_mem (show s ∈ D ∪ branches from Or.inl hs),hi⟩
  exact ⟨_,hw.mad,hw,hD.trans subset_union_left,subset_union_right⟩

theorem weakly_tight_not_plus_ramsey_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ WeaklyTight A ∧ ¬ PlusRamsey A := by
  obtain ⟨A,hm,h,hs,hb⟩ := BranchFans.weakly_tight_ch ch
  exact ⟨A,hm,h,BranchFans.not_ramsey hm.1.2 hs hb⟩

end InfinitaryCombinatorics.MADTheory
