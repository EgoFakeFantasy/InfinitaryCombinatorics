import InfinitaryCombinatorics.PCF.RecurrentHeight

/-!
# Any tail law must fix a common peak
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- At the maximal height, composing with earlier peak witnesses cannot
increase the height and the original finite-row hypothesis prevents a
decrease. This holds on a common thinning for arbitrary preassigned U. -/
theorem SelfRowCap.fixed_peak (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hn : d < n) (hm : n ≤ m) (hj : RowPeak k S i n m)
    (ha : A ⊆ S) (hpeak : ∀ j ∈ A, TailRowLevel k S j n m) (hU : CutLaw A i U) :
    HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length (finStep (k i) (m+1))) := by
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun j => finStep_regular (hk j) m) hU.ultra
  obtain ⟨r,hmr,he,hr⟩ := h.propagate hk hp hg hc hi hn hm ha hpeak hU ht
  have hre : r = m := le_antisymm (hj.2 _ (hm.trans hmr) hr) hmr
  subst r
  exact he ▸ ht

theorem SelfRowCap.bounded_peak (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hn : d < n) (hm : n ≤ m) (hj : RowPeak k S i n m)
    (ha : A ⊆ S) (hpeak : ∀ j ∈ A, TailRowLevel k S j n m)
    (hl : i ∈ StrictLimitPoints A) :
    HasTrueCofinality (frame (pairedRow k (fun _ => m)) (cutWindow (A ∩ Iio i) i hl.1))
      (length (finStep (k i) (m+1))) := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hl
  apply tcf_of_all_extensions (fun j => finStep_regular (hk j) m)
    (fun j => (hp j).trans (lt_finStep_succ _ m)) (cutWindow.positive hU hU.sites)
  intro W hW hw
  exact h.fixed_peak hk hp hg hc hi hn hm hj ha hpeak (cutWindow.law hW hw Subset.rfl).1

end InfinitaryCombinatorics.PCF
