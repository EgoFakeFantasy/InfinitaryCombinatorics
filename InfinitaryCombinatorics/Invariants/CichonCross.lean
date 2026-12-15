import InfinitaryCombinatorics.Invariants.Category
import InfinitaryCombinatorics.Invariants.Null

/-! The two covering/uniformity inequalities use a single relation with
null vertical sections and comeagre horizontal sections. -/
namespace InfinitaryCombinatorics.Invariants.Cichon
open Set Cardinal SetIdeal Filter MeasureTheory
noncomputable section
open scoped Classical

def selectColumn (y : Real₂) (n : ℕ) : ℕ :=
  if h : ∃ k, y (n+k) = true then Nat.find h else 0

def sectionN (y : Real₂) := (⋃ n, dry n) ∪ strikes (selectColumn y)
def sectionM (x : Real₂) := {y | x ∉ sectionN y}

theorem sectionN_small (y) : nullIdeal.Small (· ∈ sectionN y) :=
  nullIdeal.union_small (measure_iUnion_null (μ := law) dry_small) (strikes_small _)

theorem sectionM_small (x) : category.Small (· ∈ sectionM x) := by
  by_cases h : ∀ n, ∃ k, x (Nat.pair n k) = true
  · choose k hk using h
    let p : Pattern := fun n i => decide (i = n + k n)
    apply category.subset_small (avoid_small p (fun n => n + k n))
    intro y hy
    have hn : ¬ ∃ᶠ n in atTop, x (Nat.pair n (selectColumn y n)) = true :=
      fun he => hy (Or.inr he)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (not_frequently.mp hn)
    refine ⟨N,fun n hle hh => ?_⟩
    have hit : y (n+k n) = true := by simpa [p] using hh (n+k n) (by omega) le_rfl
    have hex : ∃ j, y (n+j) = true := ⟨_,hit⟩
    have he : selectColumn y n = k n := by
      rw [selectColumn,dif_pos hex]
      have hle' := Nat.find_min' hex hit
      have heq := (hh (n+Nat.find hex) (Nat.le_add_right _ _) (Nat.add_le_add_left hle' n)).symm.trans (Nat.find_spec hex)
      simpa [p] using heq
    exact hN n hle (by rw [he]; exact hk n)
  · push Not at h
    obtain ⟨n,hn⟩ := h
    have hd : x ∈ ⋃ n, dry n := mem_iUnion.mpr ⟨n,fun k => Bool.eq_false_iff.mpr (hn k)⟩
    exact category.subset_small category.empty_small (fun _ hy => hy (Or.inl hd))

theorem cov_null_le_non_category : covering nullIdeal ≤ uniformity category := by
  obtain ⟨s,hs,he⟩ := minimum_positive category_admissible.1
  rw [← he]
  apply le_trans _ (mk_image_le (s := s) (f := sectionN))
  apply minimumSize_le (P := Cover nullIdeal)
  constructor
  · rintro _ ⟨y,_,rfl⟩
    exact sectionN_small _
  · apply eq_univ_of_forall
    intro x
    by_contra hn
    exact hs (category.subset_small (sectionM_small x)
      (fun y hy hx => hn ⟨_,mem_image_of_mem _ hy,hx⟩))

theorem cov_category_le_non_null : covering category ≤ uniformity nullIdeal := by
  obtain ⟨s,hs,he⟩ := minimum_positive null_proper
  rw [← he]
  apply le_trans _ (mk_image_le (s := s) (f := sectionM))
  apply minimumSize_le (P := Cover category)
  constructor
  · rintro _ ⟨x,_,rfl⟩
    exact sectionM_small _
  · apply eq_univ_of_forall
    intro y
    by_contra hn
    exact hs (nullIdeal.subset_small (sectionN_small y)
      (fun x hx => Classical.byContradiction fun h => hn ⟨_,mem_image_of_mem _ hx,h⟩))

end
end InfinitaryCombinatorics.Invariants.Cichon
