import InfinitaryCombinatorics.PCF.SpectralTables

/-!
# Diagonalizing batches of spectral tests

Use the first few outer tables to trim each row selected from the inner
tables. The number of intersections per row is finite, not the number
of tests in the relevant batches.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ : Cardinal.{u}}

/-- The lower spectra can be arbitrarily large. Only the number of
upper labels in each batch is subject to its corresponding bound. -/
theorem spectral_of_batches (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (S : ℕ → Set I) (hs : ∀ n, HasSpectralSystem (fun i : S n => a i.val))
    (κ : ℕ → Cardinal.{u}) (hw : ∀ n, ℵ₁ ≤ κ n) (hi : ∀ n, #I ≤ κ n)
    (ha : ∀ n, ∀ i ∉ S n, Order.succ (κ n) < a i)
    (hc : ∀ ν < μ, ∃ n, ν ≤ κ n)
    (D : ℕ → Set Cardinal.{u}) (hd : ∀ n, #(D n) ≤ lift.{u+1} (κ n))
    (hcov : ∀ ν, Possible a ν → μ ≤ ν → ∃ n, ν ∈ D n) :
    HasSpectralSystem a := by
  classical
  have gen (ν) : ∃ T, Generates a ν T ∧ UnsplitSpectrum a T := by
    by_cases hv : Possible a ν
    · obtain ⟨W,hW⟩ := progressive_generator hr hp hv
      obtain ⟨T,⟨_,hT⟩,ht⟩ := hW.unsplit_subset hr hp
      exact ⟨T,hT,ht⟩
    refine ⟨∅,?_,?_⟩
    · intro W
      rw [no_jump_indexed hr hv,diff_empty]
    rintro _ ⟨U,_,h,_⟩
    exact (h U.empty_small).elim
  choose T hT ht using gen
  choose A hA tests using fun n => HasSpectralSystem.outer_table hr hp (hs n) (hw n)
    (hi n) (ha n) (hd n) (T := T) (fun ν _ => ht ν)
  choose B hB rows using fun n => HasSpectralSystem.inner_table hr hp (hs n)
    (fun i h => (Order.lt_succ _).trans (ha n i h)) (hd n)
  let X := {ν // Possible a ν}
  let b (x : X) := x.val
  have hit (x : X) : ∃ n, Generates a (b x) (B n x) := by
    rcases lt_or_ge (b x) μ with hl|hl
    · obtain ⟨n,h⟩ := hc _ hl
      exact ⟨n,rows n x (Or.inr h)⟩
    obtain ⟨n,h⟩ := hcov _ x.property hl
    exact ⟨n,rows n x (Or.inl h)⟩
  let m (x : X) := Nat.find (hit x)
  let C (x : X) := {i | i ∈ B (m x) x ∧ ∀ n ≤ m x, i ∈ A n (b x)}
  have hg (x : X) : Generates a (b x) (C x) := by
    have g : Generates a (b x) (B (m x) x) := Nat.find_spec (hit x)
    refine generator_of_ultra (S := C x) hr hp ?_ ?_
    · exact (belowIdeal a _).subset_small g.small (fun i (h : i ∈ C x) => h.1)
    intro U hu hτ small
    have bad := (U.finset_small_iff (Finset.range (m x + 1))
      (fun n i => i ∉ A n (b x))).mpr (fun n _ =>
        (hu.small_or_compl_small _).resolve_left (ultra_generator hr hp (hA n _) hu hτ))
    apply ultra_generator hr hp g hu hτ
    apply U.subset_small (U.union_small small bad)
    intro i hi
    exact or_iff_not_imp_right.mpr fun e => ⟨hi,fun n hn =>
      by_contra fun h => e ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),h⟩⟩
  have bd : SpectralExpansionBound a b C := by
    intro τ hτ
    have choice : ∃ n, τ ≤ κ n ∨ τ ∈ D n := by
      rcases lt_or_ge τ μ with hl|hl
      · obtain ⟨n,h⟩ := hc τ hl
        exact ⟨n,Or.inl h⟩
      obtain ⟨n,h⟩ := hcov _ hτ hl
      exact ⟨n,Or.inr h⟩
    obtain ⟨n,h⟩ := choice
    let J := belowIdeal a (Order.succ τ)
    have early := (J.finset_small_iff (Finset.range (n+1))
      (fun k => (· ∈ spectralExpansion a b (B k) (T τ)))).mpr
      (fun k _ => (hB k).expansion_small hr hp (hT τ).small)
    refine ⟨T τ,hT τ,?_⟩
    rcases h with low|high
    · apply J.subset_small early
      rintro i ⟨x,hx,hi,_⟩
      have le := Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp (hT τ).small _ hx)
      have hn : m x ≤ n := Nat.find_min' (hit x) (rows n x (Or.inr (le.trans low)))
      exact ⟨m x,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),x,hx,hi⟩
    apply J.subset_small (J.union_small early (tests n τ high _ (hT τ).small))
    rintro i ⟨x,hx,hi,ha'⟩
    rcases le_or_gt (m x) n with h|h
    · exact Or.inl ⟨m x,Finset.mem_range.mpr (Nat.lt_succ_of_le h),x,hx,hi⟩
    exact Or.inr ⟨b x,hx,ha' n h.le⟩
  exact ⟨_,bd.system hr hp (fun ν h => ⟨⟨ν,h⟩,rfl⟩) hg⟩

end InfinitaryCombinatorics.PCF
