import InfinitaryCombinatorics.PCF.ColumnPairAlternative

/-!
# True readings of both original and iterated columns on a fixed cut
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
theorem TerminalColumnPair.exact (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hi : i ∈ T ∩ D) :
    q i = horizontalRow k 0 i ∧ omegaStep (omegaStep (k i)) < p i ∧
      TerminalSquareCertificate k E i (p i) ∧
      ∀ j, FirstBlockExit k i j → horizontalRow k 0 j ≤ p i := by
  obtain ⟨_,x⟩ := z.left_read
  obtain ⟨_,y⟩ := z.right_read
  have hl := z.limits hi.2
  exact ⟨y.own z.right h hi.1 hl.2,x.high z.left h (z.forward hi),
    x.certificate z.left h hl.1 (z.right.countable _ hi.1),
    fun _ hj => x.exit_floor z.left h (z.forward hi) hj⟩

theorem TerminalColumnPair.reverse (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hi : i ∈ T ∩ D) (u : CutLaw (E ∩ D) i U) :
    U.Eventually (fun j => p j = horizontalRow k 0 j ∧ omegaStep (omegaStep (k j)) < q j) ∧
      q i = horizontalRow k 0 i ∧ omegaStep (omegaStep (k i)) < p i ∧
      HasTrueCofinality (frame (horizontalRow k 0) U) (length (p i)) ∧
      HasTrueCofinality (frame p U) (length (p i)) ∧
      HasTrueCofinality (frame q U) (length (q i)) := by
  obtain ⟨_,x⟩ := z.left_read
  obtain ⟨_,y⟩ := z.right_read
  have he := z.exact h hi
  refine ⟨U.eventually_mono u.sites (fun _ hj => ?_),he.1,he.2.1,
    x.read z.left h (u.enlarge inter_subset_left),x.iterate z.left h
    (u.enlarge (fun _ hj => (z.limits hj.2).1)),
    y.iterate z.right h (u.enlarge (fun _ hj => (z.limits hj.2).2))⟩
  have he' := z.swap.exact h hj.1
  exact ⟨he'.1,he'.2.1⟩

end InfinitaryCombinatorics.PCF
