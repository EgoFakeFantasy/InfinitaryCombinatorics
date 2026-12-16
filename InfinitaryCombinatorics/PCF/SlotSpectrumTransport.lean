import InfinitaryCombinatorics.PCF.SlotAddressCodes

/-!
# The same summed law compares the graph and the genuine cut addresses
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

theorem SlotRealization.transport (q : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (t : AddressTable k μ D p) (hD : IsClub D)
    (hJ : J.IsProper) (τ : Cardinal.{u}) :
    let K := J.fubini W
    let V := K.fubini CutFiber.law
    let L := K.pushforward (fun x => p x (m x))
    (HasTrueCofinality (frame (pairedRow k f) V) (length τ) ↔
      HasTrueCofinality (frame (slotValue u₀) J) (length τ)) ∧
    (HasTrueCofinality (frame (addressValue k μ) L) (length τ) ↔
      HasTrueCofinality (frame (slotValue u₀) J) (length τ)) := by
  exact ⟨(q.plain_quotient h hc w J).proper_iff hJ,
    (q.address_quotient h hc w t hD J).proper_iff hJ⟩

theorem SlotRealization.spectrum (q : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (t : AddressTable k μ D p) (hD : IsClub D)
    (J : Ideal (ULift.{u} ℕ)) :
    let K := J.fubini W
    let V := K.fubini CutFiber.law
    let L := K.pushforward (fun x => p x (m x))
    ReadingSet (pairedRow k f) V = ReadingSet (slotValue u₀) J ∧
    ReadingSet (addressValue k μ) L = ReadingSet (slotValue u₀) J := by
  exact ⟨(q.plain_quotient h hc w J).spectrum,
    (q.address_quotient h hc w t hD J).spectrum⟩

end InfinitaryCombinatorics.PCF
