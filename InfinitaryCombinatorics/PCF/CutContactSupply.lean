import InfinitaryCombinatorics.PCF.PanelCoupling

/-!
# No loss of stationarity on raising the first tested height
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
theorem ClubReservoir.raise_contact (w : ClubReservoir E (HighContact k E a))
    (q : TracePlateau k μ G E d) (h : CutRowData k μ G C)
    (ha : a ≤ b) (hb : d ≤ b) :
    ClubReservoir E (HighContact k E b) := by
  have hs (T : Set (Point δ)) :
      clubSites (HighContact k E a) T ⊆ clubSites (HighContact k E b) T := by
    rintro i ⟨U,hU,ht⟩
    exact ⟨U,HighContact.mono ha hU,ht⟩
  exact ⟨⟨fun _ _ hh => hh.1,fun _ _ hc => q.contact_cluster h hb hc,
    fun _ ht => stationary_mono (hs _) (w.many _ ht)⟩,
    fun _ hT hl => stationary_mono (hs _) (w.full _ hT hl)⟩

theorem FiniteRowClub.panel_reservoir (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C E G d a, E ⊆ S ∧ CutRowData k μ G C ∧ TracePlateau k μ G E d ∧
      d ≤ a ∧ 0 < a ∧ ClubReservoir E (HighContact k E a) ∧
      ∀ b ≥ a, ∀ T ⊆ E, PcfProject.Stationary T →
        PcfProject.Stationary (panelFront E (missesHats k G) b T) := by
  obtain ⟨C,E,G,d,a,hs,h,q,ha,w⟩ := hf.reservoir hm hd hu hk hb hg hc he hw hbad hS
  have h' : d ≤ a+1 := ha.trans (Nat.le_succ _)
  refine ⟨C,E,G,d,a+1,hs,h,q,h',Nat.succ_pos _,w.raise_contact q h (Nat.le_succ _) h',?_⟩
  intro b hb T ht hT
  exact h.panel_front_stationary q hd (h'.trans hb) (Nat.succ_pos _ |>.trans_le hb)
    (w.raise_contact q h ((Nat.le_succ _).trans hb) (h'.trans hb)) ht hT

end InfinitaryCombinatorics.PCF
