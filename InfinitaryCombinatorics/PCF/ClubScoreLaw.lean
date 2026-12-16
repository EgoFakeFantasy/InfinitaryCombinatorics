import InfinitaryCombinatorics.PCF.ClubStageBound

/-!
# Sh:805 obstruction: a fixed score table before the club restrictions and the outer law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

/-- Finite stages carry genuine simultaneous cut laws above every
individual club. Every ultrafilter over their union has a single original
global marginal with the same readings on all fixed rows, even though
the finite stages need not have a common positive set of cut indices. -/
theorem FiniteRowClub.pressure_tower (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C E G d a s W, E ⊆ S ∧ CutRowData k μ G C ∧ TracePlateau k μ G E d ∧ d ≤ a ∧
      ClubScoreTower k E (HighContact k E a) s W := by
  obtain ⟨C,E,G,d,a,hE,h,q,ha,hp⟩ := hf.high_pressure hm hd hu hk hb hg hc he hw hbad hS
  obtain ⟨s,W,ht⟩ := hp.tower h hd
  exact ⟨C,E,G,d,a,s,W,hE,h,q,ha,ht⟩

end InfinitaryCombinatorics.PCF
