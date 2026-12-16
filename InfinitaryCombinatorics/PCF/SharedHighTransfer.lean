import InfinitaryCombinatorics.PCF.SharedCutStationarity

/-!
# Stationary shared cuts and genuine two-level leaves: the inner-high alternative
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

theorem FiniteRowClub.stationary_shared_leaves (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ E ⊆ S, PcfProject.Stationary E ∧ (∀ i ∈ E, (k i).IsSingular) ∧
       ∃ a H G R, PcfProject.Stationary H ∧ SharedCutFamily k E H a ∧
         JechSystem (rowArray k) G ∧
         PcfProject.Stationary {i ∈ H ∩ StrictLimitPoints H |
           Order.cof (Iio i) = ℵ₀ ∧ SharedHighLeaves k G E H i a R} := by
  obtain ⟨C,_,_,G,_,_,_,L⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := L.cutRowData hm hu hk hb hg hc hw
  obtain ⟨E,hE,d,Q⟩ := hf.trace_plateau hd hu hk hg hc hw h.system hS
  obtain ⟨a,H,hH,_,hc',w⟩ := Q.shared_family h hd L.ambient hf he hbad
  obtain ⟨R,hR⟩ := w.stationary_leaves h hd Q.singular hH hc'
  exact ⟨E,hE,Q.stationary,Q.singular,a,H,_,R,hH,w,h.system,hR⟩

end InfinitaryCombinatorics.PCF
