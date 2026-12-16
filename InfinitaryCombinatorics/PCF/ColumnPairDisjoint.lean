import InfinitaryCombinatorics.PCF.ColumnPairSpacing

/-!
# Disjoint entire sub-summit spectra, including completed values outside the original carrier
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}
theorem TerminalColumnPair.disjoint (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (he : ∀ ξ < μ, ∃ i, ξ < k i) (hl : τ < μ)
    (ht : OnSupport p D τ) : ¬ OnSupport q D τ := by
  intro hu
  obtain ⟨_,x⟩ := z.left_read
  obtain ⟨_,y⟩ := z.right_read
  have hs : D ∪ StrictLimitPoints D ⊆ D :=
    union_subset Subset.rfl (strictLimitPoints_subset_of_dirSupClosed z.club.dirSupClosed)
  obtain ⟨i,hi,hp⟩ := (x.spectrum z.left h he (z.limits.trans inter_subset_left) hl).mp ht
  obtain ⟨j,hj,hq⟩ := (y.spectrum z.right h he (z.limits.trans inter_subset_right) hl).mp hu
  exact z.cross_ne h (hs hi) (hs hj) (hp.trans hq.symm)

theorem TerminalColumnPair.actual_disjoint (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (he : ∀ ξ < μ, ∃ i, ξ < k i) (hl : τ < μ)
    (ht : OnSupport (horizontalRow k 0) (E ∩ D) τ) :
    ¬ OnSupport (horizontalRow k 0) (T ∩ D) τ := by
  intro hu
  obtain ⟨_,x⟩ := z.left_read
  obtain ⟨_,y⟩ := z.right_read
  exact z.disjoint h he hl
    (((x.actual_spectrum z.left h (fun _ hj => ⟨hj.1,(z.limits hj.2).1⟩)).mp ht).mono
      inter_subset_right)
    (((y.actual_spectrum z.right h (fun _ hj => ⟨hj.1,(z.limits hj.2).2⟩)).mp hu).mono
      inter_subset_right)

end InfinitaryCombinatorics.PCF
