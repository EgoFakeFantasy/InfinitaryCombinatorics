import InfinitaryCombinatorics.PCF.InnerUpperTransfer

/-!
# All true readings of a positive row on the prescribed source ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}

theorem CutRowData.source_band (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (hν : τ ∈ ReadingSet (horizontalRow k (n+1)) ((pointNS hd h.uncountable).localize E)) :
    μ < τ ∧ ∃ m ≤ n, τ = finStep μ (m+1) := by
  obtain ⟨V,hV,hs,ht⟩ := hν
  choose f _ hh using fun m => (h.reading m).realize hV
  have hE : V.Eventually E := hs _ ⟨_,IsClub.univ,fun _ _ h' => h'.1 h'.2⟩
  have hv : GlobalScoreLaw k E V f :=
    ⟨hV,hE,fun _ hD => hs _ ⟨_,hD,fun _ hj h' => h'.1 hj⟩,hh⟩
  exact unique_tcf _ (hh (n+1)) ht ▸
    And.intro (hv.above h h.singular hc (n+1)) (hv.finite h hd h.singular hc n)

theorem ClubReservoir.row_upper (w : ClubReservoir E P) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hc : ∀ ξ < μ, ∃ i, ξ < k i) (n : ℕ) :
    (cutFiberIdeal P hd h.uncountable).Eventually fun x =>
      ∀ ν : Cardinal.{u}, HasTrueCofinality (frame (horizontalRow k (n+1)) x.law) (length ν) →
        ν ≤ finStep μ (n+1) := by
  have hr := h.reading (n+1)
  refine inner_upper (W := CutFiber.law) hr.regular hr.prog
    (fun x => (x.cut w.toClubPressure).ultra) ?_
  rw [w.law hd h.uncountable]
  intro ν hn
  obtain ⟨m,hm,rfl⟩ := (h.source_band hd hc hn).2
  exact (finStep_strictMono μ).monotone (Nat.succ_le_succ hm)

end InfinitaryCombinatorics.PCF
