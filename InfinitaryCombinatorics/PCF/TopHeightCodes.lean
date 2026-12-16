import InfinitaryCombinatorics.PCF.HeightLawReadout

/-!
# Read only the finite exponent whose value is truly attained on a fixed height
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

noncomputable section

def topHeight (μ : Cardinal.{u}) (r : ULift.{u} ℕ) := finStep μ (r.down+1)

end

def hitHeights (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (K : Ideal (CutFiber P))
    (m : CutFiber P → ℕ) : Set (ULift.{u} ℕ) :=
  {r | ∃ Q ∈ FixedHeightLaw K m, HasTrueCofinality
    (frame (rowArray k) (Q.fubini (selectedRowLaw m))) (length (topHeight μ r))}

theorem topHeight.injective (μ : Cardinal.{u}) : Function.Injective (topHeight μ) := by
  rintro ⟨r⟩ ⟨s⟩ h
  exact congrArg ULift.up (Nat.succ.inj ((finStep_strictMono μ).injective h))

theorem hitHeights.codes {g : (FixedHeightLaw K m) → ULift.{u} ℕ}
    (hg : ∀ Q, HasTrueCofinality
      (frame (rowArray k) (Q.val.fubini (selectedRowLaw m))) (length (topHeight μ (g Q)))) :
    range g = hitHeights k μ K m := by
  ext r
  constructor
  · rintro ⟨Q,rfl⟩
    exact ⟨_,Q.property,hg Q⟩
  rintro ⟨Q,hQ,ht⟩
  exact ⟨⟨Q,hQ⟩,topHeight.injective μ (unique_tcf _ (hg ⟨Q,hQ⟩) ht)⟩

end InfinitaryCombinatorics.PCF
