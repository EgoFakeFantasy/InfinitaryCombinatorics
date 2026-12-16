import InfinitaryCombinatorics.PCF.CoupledLabels

/-!
# Two exact simultaneous readings at a fixed source
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

structure CoupledRead (k : Point δ → Cardinal.{u}) (V : Ideal (Point δ)) (D : Ideal Y)
    (e : Y → CutFiber P) (r : Point δ → ℕ) (z : Y → Cardinal.{u}) : Prop where
  inner : ∀ y, HasTrueCofinality (frame (scheduledEntry k r) (e y).law) (length (z y))
  score : ∀ τ : Cardinal.{u}, HasTrueCofinality (frame z D) (length τ) ↔
    HasTrueCofinality (frame (scheduledEntry k r) V) (length τ)
  source : ∀ τ : Cardinal.{u}, HasTrueCofinality (frame (scheduledEntry k r)
    (D.fubini fun y => (e y).law)) (length τ) ↔
    HasTrueCofinality (frame (scheduledEntry k r) V) (length τ)

theorem ClubReservoir.coupled (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (q : TracePlateau k μ G E d)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hv : V.IsUltrafilterDual)
    (hs : ((pointNS hd h.uncountable).localize E).Le V)
    (hK : K.IsUltrafilterDual) (hc : K.fubini CutFiber.law = V)
    (H : J → Point δ → ℕ) {R : J → Set (CutFiber P)} (hj : #J ≤ δ)
    (hR : ∀ j, K.Eventually (R j)) :
    ∃ (Y : Type u) (e : Y → CutFiber P) (D : Ideal Y) (z : J → Y → Cardinal.{u}),
      #Y ≤ δ ∧ D.IsUltrafilterDual ∧
      D.pushforward (CutFiber.site ∘ e) = K.pushforward CutFiber.site ∧
      ∀ j, D.Eventually (fun y => e y ∈ R j) ∧ CoupledRead k V D e (H j) (z j) := by
  choose b _ ht using fun j => (h.scheduled (H j)).realize hv
  obtain ⟨Y,e,D,hY,hD,hπ,hg⟩ := w.sample h hd q he hv hs hK hc hj hR ht
  obtain ⟨z,hz⟩ := h.sample_labels w.toClubPressure hY hD fun j => (hg j).2
  refine ⟨Y,e,D,z,hY,hD,hπ,fun j => ⟨(hg j).1,(hz j).1,?_,?_⟩⟩
  · intro τ
    exact ⟨fun u => unique_tcf _ (hz j).2 u ▸ ht j,
      fun u => unique_tcf _ (ht j) u ▸ (hz j).2⟩
  · intro τ
    exact ⟨fun u => unique_tcf _ (hg j).2 u ▸ ht j,
      fun u => unique_tcf _ (ht j) u ▸ (hg j).2⟩

end InfinitaryCombinatorics.PCF
