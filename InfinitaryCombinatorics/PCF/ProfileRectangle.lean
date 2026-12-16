import InfinitaryCombinatorics.PCF.ProfileEvents

/-!
# Prescribed-law comparison for a changing pair of actual cuts and heights
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {I : Type u} {K : Ideal I} {l : I → Point δ} {t : I → ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {r : ℕ → ℕ} {h : Point δ → ℕ}
  {A : Point δ × ℕ → Cardinal.{u}} {B : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : ℕ → Point δ → Ordinal.{u}}

/-- This records factor cofinalities, not persistence of the
chosen exact upper bounds for a different law. -/
structure ProfileReading (k : Point δ → Cardinal.{u}) (i : Point δ)
    (r : ℕ → ℕ) (g : ℕ → Point δ → Ordinal.{u})
    (K : Ideal I) (l : I → Point δ) (t : I → ℕ) : Prop where
  low : K.Eventually fun y =>
    endpointCofs (g (t y)) (l y) = (g (t y) (l y)).cof ∧ (g (t y) (l y)).cof < k (l y)
  large : ∀ ρ < k i, K.Eventually fun y => ρ < (g (t y) (l y)).cof
  compare : ∀ τ : Cardinal.{u},
    HasTrueCofinality (frame (fun y => endpointCofs (g (t y)) (l y)) K) (length τ) ↔
      HasTrueCofinality (frame (fun y => finStep (k i) (r (t y)+1)) K) (length τ)
  classify : ∀ τ : Cardinal.{u},
    HasTrueCofinality (frame (fun y => endpointCofs (g (t y)) (l y)) K) (length τ) ↔
      FloorReading (k i) K (r ∘ t) τ

/-- Z contains an entire final segment of every original inner
ladder. The height budget is attached to the owner, not the leaf. -/
structure ProfileRectangle (k : Point δ → Cardinal.{u}) (i : Point δ)
    (Y Z : Set (Point δ)) (e : ℕ → Point δ)
    (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ) (h : Point δ → ℕ)
    (r : ℕ → ℕ) (g : ℕ → Point δ → Ordinal.{u}) : Prop where
  sub : Z ⊆ Y
  retain : ∀ j ∈ range e, (innerCutLaw x j).Eventually Z
  grow : ∀ n, ∃ j < i, ∀ l ∈ Z, j < l → n < h (q l)
  read : ∀ {I : Type u}, #I ≤ δ → ∀ K : Ideal I, K.IsProper →
    ∀ (l : I → Point δ) (t : I → ℕ),
      K.Eventually (fun y => l y ∈ Z) →
      (∀ j < i, K.Eventually fun y => j < l y) →
      K.Eventually (fun y => t y ≤ h (q (l y))) →
      ProfileReading k i r g K l t

end InfinitaryCombinatorics.PCF
