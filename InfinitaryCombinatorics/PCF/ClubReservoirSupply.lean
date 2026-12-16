import InfinitaryCombinatorics.PCF.ClubReservoir

/-!
# Actual high-law reservoirs in any prescribed stationary source
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem FiniteRowClub.reservoir (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C E G d a, E ⊆ S ∧ CutRowData k μ G C ∧ TracePlateau k μ G E d ∧
      d ≤ a ∧ ClubReservoir E (HighContact k E a) := by
  obtain ⟨C,_,_,G,_,_,_,L⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := L.cutRowData hm hu hk hb hg hc hw
  obtain ⟨E,hE,d,q⟩ := hf.trace_plateau hd hu hk hg hc hw h.system hS
  obtain ⟨a,ha,hs⟩ := q.stock h L.ambient hd hf he hbad
  exact ⟨C,_,G,d,a,fun _ h' => hE h'.1,h,q.restrict hs (fun _ h' => h'.1),ha,
    q.reservoir h hd ha hs⟩

end InfinitaryCombinatorics.PCF
