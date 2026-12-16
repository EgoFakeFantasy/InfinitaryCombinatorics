import InfinitaryCombinatorics.PCF.ColumnPairReadings

/-!
# The reversal holds modulo bounded on every later chosen cofinal subfamily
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
theorem TerminalColumnPair.bounded (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hi : i ∈ T ∩ D)
    (hs : S ⊆ E ∩ D) (hl : i ∈ StrictLimitPoints S) :
    (∀ j ∈ S, p j = horizontalRow k 0 j ∧ omegaStep (omegaStep (k j)) < q j) ∧
      q i = horizontalRow k 0 i ∧ omegaStep (omegaStep (k i)) < p i ∧
      HasTrueCofinality (frame (horizontalRow k 0) (cutWindow (S ∩ Iio i) i hl.1)) (length (p i)) ∧
      HasTrueCofinality (frame p (cutWindow (S ∩ Iio i) i hl.1)) (length (p i)) ∧
      HasTrueCofinality (frame q (cutWindow (S ∩ Iio i) i hl.1)) (length (q i)) := by
  obtain ⟨_,x⟩ := z.left_read
  obtain ⟨_,y⟩ := z.right_read
  have he := z.exact h hi
  refine ⟨fun _ hj => ?_,he.1,he.2.1,
    x.actual_bounded z.left h (hs.trans inter_subset_left) hl,
    x.bounded z.left h (fun _ hj => (z.limits (hs hj).2).1) hl,
    y.bounded z.right h (fun _ hj => (z.limits (hs hj).2).2) hl⟩
  have he' := z.swap.exact h (hs hj)
  exact ⟨he'.1,he'.2.1⟩

theorem TerminalColumnPair.many (z : TerminalColumnPair k μ G E T D d b p q)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hs : PcfProject.Stationary S) :
    PcfProject.Stationary ((T ∩ D) ∩ StrictLimitPoints S) := by
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  exact stationary_inter_isClub hco (stationary_inter_isClub hco z.right.stationary z.club)
    (strictLimitPoints_isClub hco (stationary_isCofinal hs))

end InfinitaryCombinatorics.PCF
