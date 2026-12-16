import InfinitaryCombinatorics.PCF.ObservedPeak

/-!
# The observed maximum fixes its own row on observers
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
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
/-- The true value is fixed for the original ideal U, so the observer
may later be restricted without changing the value. -/
theorem ObservedColumn.fixed (h : ObservedColumn k μ G S X d n)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hm : n ≤ m) (hj : RowPeak k X i n m)
    (ha : A ⊆ S) (hpeak : ∀ j ∈ A, TailRowLevel k X j n m) (hU : CutLaw A i U) :
    HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length (finStep (k i) (m+1))) := by
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => m))
    (fun j => finStep_regular (hk j) m) hU.ultra
  obtain ⟨r,hmr,he,hr⟩ := h.substitute hk hp hg hc hi hm ha hpeak hU ht
  have hre : r = m := le_antisymm (hj.2 _ (hm.trans hmr) hr) hmr
  subst r
  exact he ▸ ht

/-- A height seen as a maximum on *some* cofinal restriction of the
original sources. Subsets of the observers do not enter this definition. -/
def observedPalette (k : Point δ → Cardinal.{u}) (S X : Set (Point δ)) (n : ℕ) :=
  {m | ∃ Y ⊆ X, IsCofinal Y ∧ ObservedPeak k S Y n m}

theorem ObservedPeak.mono_height (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : PcfProject.Stationary S) (h : ObservedPeak k S Y n m)
    (h' : ObservedPeak k S X n r) (hy : Y ⊆ X) : m ≤ r := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  obtain ⟨D,hD,hp⟩ := h.2
  obtain ⟨E,hE,hq⟩ := h'.2
  obtain ⟨i,hi,hdi,hei⟩ := stationary_meets_club hs (hD.inter hcf hE)
  exact (hq i ⟨hi,hei⟩).2 m h.1 ((hp i ⟨hi,hdi⟩).1.mono hy)

end InfinitaryCombinatorics.PCF
