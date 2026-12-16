import InfinitaryCombinatorics.PCF.CoupledRead

/-!
# Marked source events and owner clubs on one small index
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

theorem ClubReservoir.region (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (q : TracePlateau k μ G E d)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hv : V.IsUltrafilterDual)
    (hs : ((pointNS hd h.uncountable).localize E).Le V)
    (hK : K.IsUltrafilterDual) (hl : (cutFiberIdeal P hd h.uncountable).Le K)
    (hc : K.fubini CutFiber.law = V)
    (H : J → Point δ → ℕ) (hj : #J ≤ δ)
    {F B : J → Set (Point δ)} (hF : ∀ j, IsClub (F j)) (hB : ∀ j, V.Eventually (B j)) :
    ∃ (Y : Type u) (e : Y → CutFiber P) (D : Ideal Y) (z : J → Y → Cardinal.{u}),
      #Y ≤ δ ∧ D.IsUltrafilterDual ∧
      D.pushforward (CutFiber.site ∘ e) = K.pushforward CutFiber.site ∧
      ∀ j, D.Eventually (fun y => e y ∈ fiberRegion P (F j) ∧ (e y).law.Eventually (B j)) ∧
        CoupledRead k V D e (H j) (z j) := by
  let R (j : J) := {x : CutFiber P | x ∈ fiberRegion P (F j) ∧ x.law.Eventually (B j)}
  refine w.coupled (R := R) h hd q he hv hs hK hc H hj ?_
  intro j
  have hm : K.Eventually (fiberRegion P (F j)) := hl _ ⟨_,hF j,fun _ hx hn => hn hx⟩
  have hb : (K.fubini CutFiber.law).Eventually (B j) := hc.symm ▸ hB j
  exact K.eventually_and hm ((Ideal.fubini_eventually_iff K CutFiber.law _).mp hb)

end InfinitaryCombinatorics.PCF
