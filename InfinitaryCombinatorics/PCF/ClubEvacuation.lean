import InfinitaryCombinatorics.PCF.ClubEscapeChoice

/-!
# High simultaneous club pressure from the original failure, on any prescribed stationary trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem FiniteRowClub.high_pressure (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C E G d a, E ⊆ S ∧ CutRowData k μ G C ∧ TracePlateau k μ G E d ∧
      d ≤ a ∧ ClubPressure E (HighContact k E a) := by
  obtain ⟨C,_,_,G,_,_,_,L⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := L.cutRowData hm hu hk hb hg hc hw
  obtain ⟨E,hE,d,q⟩ := hf.trace_plateau hd hu hk hg hc hw h.system hS
  obtain ⟨a,ha,hp⟩ := q.contact_pressure h hd L.ambient hf he hbad
  exact ⟨C,E,G,d,a,hE,h,q,ha,hp⟩

end InfinitaryCombinatorics.PCF
