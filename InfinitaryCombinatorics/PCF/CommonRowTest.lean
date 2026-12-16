import InfinitaryCombinatorics.PCF.RawRowCarrier

/-!
# Add the entire finite cut test to any prescribed finite lower screen
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
  {P R : Finset Cardinal.{u}} {x : Point δ} {z : Point δ → ℕ}
/-- Includes the countable-cofinality case. No regularity or membership
of the user-supplied lower labels in the spectrum is required. -/
theorem CutRowData.common_test (h : CutRowData k μ G C)
    (hU : CutLaw Q i U) (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hh : horizontalRow k 0 i < τ) (hr : ∀ γ ∈ R, γ < τ) :
    ∃ (P : Finset Cardinal.{u}) (x : Point δ) (Y : Set (Point δ)) (z : Point δ → ℕ),
      R ⊆ P ∧ (∀ γ ∈ P, γ < τ) ∧
      (∀ n, ∃ γ ∈ P, G (horizontalRow k n i) ⊆ G γ) ∧
      x < i ∧ RawRowCarrier k G Q P x Y z := by
  classical
  obtain ⟨L,hle,hL⟩ := h.cut_test i
  let P := R ∪ L
  have hv : ∀ γ ∈ P, γ < τ := by
    intro γ hγ
    exact (Finset.mem_union.mp hγ).elim (hr γ) (fun hl => (hle γ hl).trans_lt hh)
  have hm : U.Eventually fun l => ∀ γ ∈ P, (l,0) ∉ G γ := by
    refine finite_site_tests (P₁ := fun γ l => (l,0) ∉ G γ) ?_
    intro γ hγ
    exact (hU.ultra.eventually_or_eventually_not _).resolve_left fun hd =>
      (hv γ hγ).not_ge (terminal_le_of_mem h.aleph h.size h.system hU.ultra ht hd)
  have he : ∃ x ∈ Q ∩ Iio i, ∀ γ ∈ P, (x,0) ∉ G γ := by
    by_contra! hn
    apply hU.ultra.1.not_eventually_of_forall_not _ (U.eventually_and hU.sites hm)
    intro l hl
    obtain ⟨γ,hγ,ha⟩ := hn l hl.1
    exact hl.2 γ hγ ha
  obtain ⟨x,⟨hx,hi⟩,ha⟩ := he
  obtain ⟨Y,z,p⟩ := h.carrier hx ha
  refine ⟨P,x,Y,z,Finset.subset_union_left,hv,?_,hi,p⟩
  intro n
  obtain ⟨γ,hγ,hs⟩ := hL n
  exact ⟨γ,Finset.mem_union_right _ hγ,hs⟩

end InfinitaryCombinatorics.PCF
