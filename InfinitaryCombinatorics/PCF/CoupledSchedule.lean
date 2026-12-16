import InfinitaryCombinatorics.PCF.PrescribedClubRead

/-!
# Localize one chosen source simultaneously for all moving slots
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

theorem ClubReservoir.sample (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (q : TracePlateau k μ G E d)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hv : V.IsUltrafilterDual)
    (hs : ((pointNS hd h.uncountable).localize E).Le V)
    (hK : K.IsUltrafilterDual) (hc : K.fubini CutFiber.law = V)
    {R : J → Set (CutFiber P)} (hj : #J ≤ δ) (hR : ∀ j, K.Eventually (R j))
    (ht : ∀ j, HasTrueCofinality (frame (scheduledEntry k (H j)) V) (length (ν j))) :
    ∃ (Y : Type u) (e : Y → CutFiber P) (D : Ideal Y),
      #Y ≤ δ ∧ D.IsUltrafilterDual ∧
      D.pushforward (CutFiber.site ∘ e) = K.pushforward CutFiber.site ∧
      ∀ j, D.Eventually (fun y => e y ∈ R j) ∧
        HasTrueCofinality (frame (scheduledEntry k (H j))
          (D.fubini fun y => (e y).law)) (length (ν j)) := by
  refine joint_law_marginal CutFiber.site (mk_ord_toType _).le (p := fun j i => (i,H j i)) (b := ν)
    h.uncountable.le hj h.pair_small (mk_ord_toType _).le
    (rowArray_regular h.aleph)
    (fun x => (h.large x.1).trans (base_lt_horizontalRow k x.2 x.1))
    h.system hK (fun x => (x.cut w.toClubPressure).ultra) hR ?_
    (fun j i => (q.small_entry h hd (i,H j i)).trans (h.scheduled_above hd he hv hs (ht j)))
  rw [hc]
  exact ht

end InfinitaryCombinatorics.PCF
