import InfinitaryCombinatorics.PCF.PacketClubSystem

/-!
# All late rows escape or one nested tail system synchronizes jumps

A necessary alternative for failure of Gitik–Schindler–Shelah
Theorem 2.7. The first case need not have a common ultrafilter.
The second uses a single family of windows even after further
club restriction, not an intersection of stationary sets.
Neither alternative is excluded.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

theorem FiniteRowClub.coherent_jump_alternative (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hA : IsClub A) :
    ∃ C ⊆ A, IsClub C ∧ ∃ B E d, E ⊆ C ∧ JechSystem (rowArray k) B ∧
      TracePlateau k μ B E d ∧
      ((∃ a, PcfProject.Stationary {i ∈ E | FullRowExit k C i a}) ∨
        ∃ S p q ε, (∀ n, S n ⊆ E) ∧ StationaryPackets k B C S p q ε ∧
          PacketClubSystem k μ C E S p q ε) := by
  obtain ⟨F,hF,D,B',P,r,f,h⟩ := hf.receiver_data hm hd hu hk hb hg hc hw hA
  have hs := h.levels.level 0
  have hsub := h.levels.below 0
  refine ⟨F,hF,h.ambient,B',P 0,r 0,hsub,h.system,hs,?_⟩
  rcases hs.frequent_or_all hm hd hu hk hb hg hc h.system h.rows with hx|hx
  · obtain ⟨L,p',q',b,hL,hst⟩ := stationary_packet_chain hd hu hsub hx
    exact Or.inr ⟨L,p',q',b,hL,hst,
      hst.club_system hf hm hd hu hk hb hg hc he hw h.system hs (hL 0) hbad⟩
  exact Or.inl hx

end InfinitaryCombinatorics.PCF
