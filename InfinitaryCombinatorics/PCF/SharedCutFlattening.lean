import InfinitaryCombinatorics.PCF.OuterLeafStation

/-!
# Two stationary selections, not one amalgamated ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {D : Set (Point δ)} {d N : ℕ}

/-- Both statements use one trace plateau and one generator system.
Their two stationary sets of cuts, supports, ladders, lengths and
cutoffs are not identified. The second choice need not be high
at the intermediate stations. -/
theorem FiniteRowClub.stationary_double_alternatives (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    ∃ C E G, CutRowData k μ G C ∧ PcfProject.Stationary E ∧
      (∀ i ∈ E, (k i).IsSingular ∧ Order.cof (Iio i) = ℵ₀) ∧
      (∃ a H R, PcfProject.Stationary H ∧ SharedCutFamily k E H a ∧
         PcfProject.Stationary {i ∈ H ∩ StrictLimitPoints H |
           Order.cof (Iio i) = ℵ₀ ∧ SharedHighLeaves k G E H i a R}) ∧
      (∃ a R, PcfProject.Stationary {i ∈ StrictLimitPoints E |
        Order.cof (Iio i) = ℵ₀ ∧ SharedOuterLeaves k G E i a R}) := by
  have hS : PcfProject.Stationary (univ : Set (Point δ)) := by
    intro A hA
    obtain ⟨j,hj,_⟩ := hA.isCofinal (point_nonempty hd).some
    exact ⟨j,trivial,hj⟩
  obtain ⟨C,_,_,G,_,_,_,L⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := L.cutRowData hm hu hk hb hg hc hw
  obtain ⟨_,h₀⟩ := hf.stationary_strict_ladders hm hd hu hk hb hg hc he hw hbad hS
  obtain ⟨E,hE,d,Q⟩ := hf.trace_plateau hd hu hk hg hc hw h.system h₀
  have hcf : ∀ i ∈ E, Order.cof (Iio i) = ℵ₀ := fun _ hi => (hE hi).2.1
  obtain ⟨a,H,hH,_,hc',w⟩ := Q.shared_family h hd L.ambient hf he hbad
  obtain ⟨R,hR⟩ := w.stationary_leaves h hd Q.singular hH hc'
  exact ⟨C,E,_,h,Q.stationary,fun i hi => ⟨Q.singular i hi,hcf i hi⟩,
    ⟨a,H,R,hH,w,hR⟩,Q.outer_stationary h hd hcf hf he hbad⟩

end InfinitaryCombinatorics.PCF
