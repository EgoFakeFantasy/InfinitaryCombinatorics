import InfinitaryCombinatorics.PCF.PeakFixedColour

/-!
# Which colour does each extension of the law read?
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
/-- Both laws in this test may be completely unrelated. The same
sub-μ label cannot identify different numerical peak heights. -/
theorem PeakSeparation.colour_eq (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hv : τ < μ)
    (ho : OnSupport (pairedRow k (fun _ => p n)) (H ∩ (C ∩ Ioi t)) τ)
    (hi : OnSupport (pairedRow k (fun _ => p m)) (H ∩ (C ∩ Ioi t)) τ) :
    p n = p m :=
  le_antisymm (le_of_not_gt (hs.colour_lt_impossible h hd hk hp hg hv
    (hi.mono inter_subset_left) (ho.mono inter_subset_right)))
    (le_of_not_gt (hs.colour_lt_impossible h hd hk hp hg hv
      (ho.mono inter_subset_left) (hi.mono inter_subset_right)))

/-- Test an arbitrary ultrafilter extension, **not** just a law on a graph.
The alternative records the actual height or divergence of that extension. -/
theorem PeakGeneratorGrid.inspect (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hz : ∀ y, #I < rowArray k y) (hK : K.IsProper)
    (he : K.Eventually fun l => e l ∈ H ∩ X)
    (ht : HasTrueCofinality (frame (fun l => finStep (k (e l)) (p (d' l)+1)) K)
      (length τ)) (hJ : J.IsUltrafilterDual) (hl : K.Le J) :
    (∃ n, (J.Eventually fun l => p (d' l) = p n) ∧
      OnSupport (pairedRow k (fun _ => p n)) (H ∩ X) τ) ∨
    (HeightDiverges J d' ∧ OnSupport (horizontalRow k 0) X τ) := by
  have ht' := h.system.readout_extend (rowArray_regular hk) (rowArray_progressive hk hp)
    hz hK hJ.1 hl (fun l => (e l,p (d' l)+1)) (τ := τ) ht
  have he' : J.Eventually fun l => e l ∈ H ∩ X := hl _ he
  by_cases hc : ∃ n, J.Eventually fun l => d' l = n
  · obtain ⟨n,hn⟩ := hc
    have hq : J.Eventually fun l => p (d' l) = p n :=
      J.eventually_mono hn fun _ hv => congrArg p hv
    exact Or.inl ⟨n,hq,h.colour_support hk hp hz hJ he' hq ht'⟩
  have hd : HeightDiverges J d' :=
    (hJ.pushforward d').eventually_nat_lt_of_forall_ne_excludePoint
      fun n hn => hc ⟨n,(hJ.pushforward_eq_excludePoint_iff_eventually_eq _ _).mp hn⟩
  have hu := hJ.pushforward e
  have hf : J.Eventually fun l => e l ∈ H := J.eventually_mono he' fun _ hi => hi.1
  have hx : J.Eventually fun l => e l ∈ X := J.eventually_mono he' fun _ hi => hi.2
  exact Or.inr ⟨hd,_,hu,fun hn => (hu.small_iff_not_eventually _).mp hn hx,
    (h.marginal hk hp hw hz hJ.1 hf hd).mp ht'⟩

end InfinitaryCombinatorics.PCF
