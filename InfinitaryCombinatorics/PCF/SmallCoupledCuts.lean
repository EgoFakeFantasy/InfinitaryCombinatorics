import InfinitaryCombinatorics.PCF.RescheduledScores

/-!
# Fix a source law and one owner marginal before the whole list of requests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}
  {F B : J → Set (Point δ)} {z : J → Y → Cardinal.{u}} {s : ℕ → Y → Cardinal.{u}}
  {e' : Y → CutFiber (HighContact k E a)}

/-- The operator keeps a chosen compatible owner marginal exactly.
For the original source law only the requested events and products
(including all fixed rows) are asserted, not equality of all events. -/
theorem ClubReservoir.small_source (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (q : TracePlateau k μ G E d)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hv : V.IsUltrafilterDual)
    (hs : ((pointNS hd h.uncountable).localize E).Le V) :
    ∃ L : Ideal (Point δ), L.IsUltrafilterDual ∧ (pressureIdeal P hd h.uncountable).Le L ∧
      ∀ {J : Type u} (H : J → Point δ → ℕ), #J ≤ δ →
        ∀ F B : J → Set (Point δ), (∀ j, IsClub (F j)) → (∀ j, V.Eventually (B j)) →
        ∃ (Y : Type u) (e : Y → CutFiber P) (D : Ideal Y)
          (z : J → Y → Cardinal.{u}) (s : ℕ → Y → Cardinal.{u}),
          D.pushforward (CutFiber.site ∘ e) = L ∧ ScheduledLift k V H F B e D z s := by
  obtain ⟨K,hK,hl,hπ,hc⟩ := w.lift_source hd h.uncountable hv hs
  exact ⟨_,hK.pushforward CutFiber.site,hπ,
    fun {_} H hj _ _ hF hB => w.schedules_over h hd q he hv hs hK hl hc H hj hF hB⟩

end InfinitaryCombinatorics.PCF
