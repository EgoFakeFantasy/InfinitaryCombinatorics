import InfinitaryCombinatorics.PCF.GlobalPlateauCriterion

/-!
# Every compatible cut lift can be tested at the same positive source trace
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

theorem ClubReservoir.trace_lift (w : ClubReservoir E P) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (ht : T ⊆ E) (hs : PcfProject.Stationary T) :
    ∃ K : Ideal (CutFiber P), K.IsProper ∧ (cutFiberIdeal P hd hu).Le K ∧
      (pressureIdeal P hd hu).Le (K.pushforward CutFiber.site) ∧
      K.fubini CutFiber.law = (pointNS hd hu).localize T := by
  apply w.proper_source hd hu (global_trace_proper hd hu hs)
  exact fun _ hx => (pointNS hd hu).subset_small hx fun _ hj => ⟨hj.1,ht hj.2⟩

theorem ClubReservoir.trace_sites (w : ClubReservoir E P)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hle : (cutFiberIdeal P hd hu).Le K)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ j, ξ < k j) :
    ∀ ξ < μ, (K.fubini CutFiber.law).Eventually (fun j => ξ < k j) := by
  have hl := fubini_above hle CutFiber.law
  rw [w.law hd hu] at hl
  exact fun _ hh => hl _ (h.trace_cofinal hd hc E _ hh)

end InfinitaryCombinatorics.PCF
