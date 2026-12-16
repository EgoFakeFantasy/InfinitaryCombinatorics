import InfinitaryCombinatorics.PCF.FiberCountable

/-!
# One table works for all heights and all laws meeting one club
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}

def AddressTable (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (D : Set (Point δ)) (p : CutFiber P → ℕ → AddressBook δ) : Prop :=
  ∀ x ∈ fiberRegion P D, ∀ n, RowAddress n (p x n) ∧
    HasTrueCofinality (frame (horizontalRow k (n+1)) x.law) (length (addressValue k μ (p x n)))

theorem ClubReservoir.address_table (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (q : TracePlateau k μ G E d) :
    ∃ (D : Set (Point δ)) (p : CutFiber P → ℕ → AddressBook δ),
      IsClub D ∧ AddressTable k μ D p := by
  classical
  obtain ⟨D,hD,hall⟩ := cutFiberIdeal.list P hd h.uncountable _ (w.row_upper h hd hc)
  have hs (x : CutFiber P) (n : ℕ) :
      ∃ z : AddressBook δ, x ∈ fiberRegion P D → RowAddress n z ∧
        HasTrueCofinality (frame (horizontalRow k (n+1)) x.law) (length (addressValue k μ z)) := by
    by_cases hx : x ∈ fiberRegion P D
    · have hx' := x.cut w.toClubPressure
      obtain ⟨τ,_,ht⟩ := (h.reading (n+1)).realize hx'.ultra
      obtain ⟨z,hz,hv⟩ := q.address h hx'.ultra
        (x.law.eventually_mono hx'.sites (fun _ hi => hi.1)) ht (hall x hx n _ ht)
      exact ⟨z,fun _ => ⟨hz,hv.symm ▸ ht⟩⟩
    exact ⟨.inr (ULift.up 0),fun h' => (hx h').elim⟩
  choose p hp using hs
  exact ⟨D,p,hD,fun x hx n => hp x n hx⟩

end InfinitaryCombinatorics.PCF
