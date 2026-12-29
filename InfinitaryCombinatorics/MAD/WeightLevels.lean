import InfinitaryCombinatorics.MAD.WeightLimits

/-!
# No proper P-ideal on a positive restriction

Take a full layer of each prescribed integral width on every block
where it fits. A single small pseudounion would bound all those widths.
Positive restrictions have the same form.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth
open Set MADTheory
variable {C : ℕ → Set ℕ} {h : ℕ → ℕ}

theorem localize (C : ℕ → Set ℕ) (h : ℕ → ℕ) (X : Set ℕ) :
    (weightedWidth C h).localize (· ∈ X) = weightedWidth (fun n => X ∩ C n) h := by
  apply PcfProject.Ideal.ext
  intro T
  change (∃ k : ℕ, ∀ n, (({i | T i} ∩ X) ∩ C n).encard ≤ ((k * h n : ℕ) : ENat)) ↔ _
  simp only [weightedWidth,inter_assoc]

theorem layer (hc : ∀ n, (C n).Finite)
    (dis : Pairwise (fun i j => Disjoint (C i) (C j))) (h : ℕ → ℕ) (r : ℕ) :
    ∃ S : Set ℕ, (weightedWidth C h).Small (· ∈ S) ∧
      ∀ n, (S ∩ C n).ncard = min (r * h n) (C n).ncard := by
  choose V sub card using fun n =>
    Set.exists_subset_card_eq (min_le_right (r * h n) (C n).ncard)
  have eq (n) : (⋃ j, V j) ∩ C n = V n := by
    apply Subset.antisymm _ (subset_inter (subset_iUnion _ _) (sub n))
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx.1
    have same : j = n := by_contra fun ne => disjoint_left.mp (dis ne) (sub _ hj) hx.2
    exact same ▸ hj
  have cap (n) := (congrArg Set.ncard (eq n)).trans (card n)
  exact ⟨_,(small_iff hc _).mpr ⟨r,fun n => (cap n).trans_le (min_le_left _ _)⟩,cap⟩

theorem not_pIdeal (hc : ∀ n, (C n).Finite)
    (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (pos : ∀ n, 0 < h n) (ok : (weightedWidth C h).IsProper) :
    ¬ PIdeal (weightedWidth C h) := by
  intro hp
  choose S small hit using layer hc dis h
  obtain ⟨B,hb,bound⟩ := hp S small
  obtain ⟨r,cap⟩ := (small_iff hc B).mp hb
  have diff : (S (r+1) \ B).Finite := bound (r+1)
  obtain ⟨m,high⟩ := (diff.biUnion fun x _ => locallyFinite_of_disjoint dis x).bddAbove
  obtain ⟨n,late,wide⟩ := large_block hc pos ok (r+1) (m+1)
  have sub : S (r+1) ∩ C n ⊆ B ∩ C n := by
    refine fun x hx => ⟨by_contra fun out => ?_,hx.2⟩
    exact (Nat.not_succ_le_self m) (late.trans
      (high (mem_iUnion₂.mpr ⟨x,⟨hx.1,out⟩,hx.2⟩)))
  have le := (ncard_le_ncard sub ((hc n).subset inter_subset_right)).trans (cap n)
  rw [hit,min_eq_left wide.le] at le
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self r) (pos n)).not_ge le

theorem not_pIdeal_localize (hc : ∀ n, (C n).Finite)
    (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (pos : ∀ n, 0 < h n) {X : Set ℕ} (live : Positive (weightedWidth C h) X) :
    ¬ PIdeal ((weightedWidth C h).localize (· ∈ X)) := by
  have ok : ((weightedWidth C h).localize (· ∈ X)).IsProper :=
    ((weightedWidth C h).localize_isProper_iff X.Mem).mpr live
  rw [localize] at ok ⊢
  exact not_pIdeal (fun n => (hc n).subset inter_subset_right)
    (fun _ _ ne => (dis ne).mono inter_subset_right inter_subset_right) pos ok

end InfinitaryCombinatorics.SetIdeal.weightedWidth
