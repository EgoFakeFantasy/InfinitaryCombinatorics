import InfinitaryCombinatorics.PCF.HeightLawFamily

/-!
# A fixed-height extension gives an actual reading in the corresponding finite band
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

theorem selectedRowLaw.fixed (h : K.Eventually (fun x => m x = n)) :
    K.fubini (selectedRowLaw m) =
      (K.fubini CutFiber.law).pushforward (fun j => (j,n+1)) :=
  fubini_ae_congr (W := selectedRowLaw m)
    (W' := fun x => x.law.pushforward (fun j => (j,n+1)))
    (K.eventually_mono h fun x hx => by unfold selectedRowLaw; rw [hx])

theorem ClubReservoir.fixed_band (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (hK : K.IsUltrafilterDual) (hl : (cutFiberIdeal P hd h.uncountable).Le K)
    (hm : K.Eventually (fun x => m x = n)) :
    ∃ r ≤ n, HasTrueCofinality (frame (rowArray k) (K.fubini (selectedRowLaw m)))
      (length (finStep μ (r+1))) := by
  have hu := hK.fubini CutFiber.law (fun x => (x.cut w.toClubPressure).ultra)
  have hh := fubini_above hl CutFiber.law
  rw [w.law hd h.uncountable] at hh
  obtain ⟨τ,_,ht⟩ := (h.reading (n+1)).realize hu
  have ht' : τ ∈ ReadingSet (horizontalRow k (n+1)) ((pointNS hd h.uncountable).localize E) :=
    ⟨_,hu,hh,ht⟩
  obtain ⟨r,hr,rfl⟩ := (h.source_band hd hc ht').2
  refine ⟨r,hr,?_⟩
  rw [selectedRowLaw.fixed hm]
  exact (readout_tcf_iff (fun j => (j,n+1)) (rowArray_regular h.aleph)
    (fun t => (h.size t.1).trans (base_lt_horizontalRow k t.2 t.1)) hu _).mpr ht

end InfinitaryCombinatorics.PCF
