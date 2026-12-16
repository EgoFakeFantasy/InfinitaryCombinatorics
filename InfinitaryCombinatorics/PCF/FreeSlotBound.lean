import InfinitaryCombinatorics.PCF.TerminalTotalLaw

/-!
# On any free sum the source graph bounds the true code from above
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

theorem slotValue.above (hm : μ.IsSingular) (hJ : FreeHeights J)
    (ht : HasTrueCofinality (frame (slotValue u₀) J) (length τ)) :
    omegaStep μ < τ := by
  have hr := slotValue.regular u₀ hm
  have hτ := true_length_regular hr hJ.ultra.1 ht
  refine lt_of_le_of_ne (le_of_not_gt ?_) (fun he =>
    (omegaStep_singular hm.aleph0_le).not_isRegular (he.symm ▸ hτ))
  intro hh
  obtain ⟨n,hn⟩ := below_omegaStep hh
  have hs : OnSupport (slotValue u₀) {s | n ≤ s.down} τ :=
    ⟨J,hJ.ultra,fun hj => (hJ.ultra.small_iff_not_eventually _).mp hj (hJ.tail n),ht⟩
  obtain ⟨s,hs,hl⟩ := hs.lower hr
  exact hl.not_gt (hn.trans_le ((finStep_strictMono μ).monotone
    (Nat.succ_le_succ (le_trans (show n ≤ s.down from hs) (u₀.grows _)))))

theorem SlotRealization.source_le (z₀ : SlotRealization u₀ hd hu f m W)
    (w : ClubReservoir E P) (J : Ideal (ULift.{u} ℕ)) :
    ((pointNS hd hu).localize E).Le ((J.fubini W).fubini CutFiber.law) := by
  have hl := fubini_above (z₀.extension J) CutFiber.law
  rw [w.law hd hu] at hl
  exact hl

theorem SlotRealization.free (z₀ : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (q : TracePlateau k μ G E d)
    (p₀ : AboveGlobalOmega k μ E hd hu) (ha : d ≤ a)
    (hJ : FreeHeights J) :
    HasTrueCofinality (frame (slotValue u₀) J) (length (Order.succ (omegaStep μ))) := by
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (slotValue.regular u₀ h.singular) hJ.ultra
  have hb := z₀.plain_quotient h hc w J
  have hl := p₀.ceiling h hc q (hb.proper hJ.ultra.1) (z₀.source_le w J)
    (fun j => ha.trans (z₀.source j)) ((hb.proper_iff hJ.ultra.1).mpr ht)
  have he : ν = Order.succ (omegaStep μ) :=
    le_antisymm hl (Order.succ_le_iff.mpr (slotValue.above h.singular hJ ht))
  exact he ▸ ht

end InfinitaryCombinatorics.PCF
