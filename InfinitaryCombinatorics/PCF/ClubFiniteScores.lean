import InfinitaryCombinatorics.PCF.ClubEvacuation

/-!
# One nested system of cuts for all finite initial lists of products
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

/-- The values for any finite initial list are realized jointly by
every law in the corresponding stage, not by a row-dependent law. -/
structure ClubScoreTower (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (P : Point δ → Set (Ideal (Point δ))) (s : ℕ → Point δ → Cardinal.{u})
    (W : ℕ → Point δ → Set (Ideal (Point δ))) : Prop where
  zero : W 0 = P
  pressure : ∀ n, ClubPressure E (W n)
  shrink : ∀ n i, W (n+1) i ⊆ W n i
  scores : ∀ n, ClubReading (s n)
  reads : ∀ n i U, U ∈ W (n+1) i →
    HasTrueCofinality (frame (horizontalRow k n) U) (length (s n i))

theorem ClubPressure.tower (v : ClubPressure E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) :
    ∃ s W, ClubScoreTower k E P s W := by
  classical
  let A := {Q : Point δ → Set (Ideal (Point δ)) // ClubPressure E Q}
  have step (n : ℕ) (X : A) : ∃ (z : Point δ → Cardinal.{u}) (Y : A),
      ClubReading z ∧ (∀ i, Y.val i ⊆ X.val i) ∧
      ∀ i U, U ∈ Y.val i → HasTrueCofinality (frame (horizontalRow k n) U) (length (z i)) := by
    obtain ⟨z,Y,hz,hY,he,hr⟩ := X.property.score (h.reading n) hd h.uncountable
    exact ⟨z,⟨Y,hY⟩,hz,he,hr⟩
  choose z g hz he hr using step
  let S : ℕ → A := Nat.rec ⟨P,v⟩ g
  exact ⟨fun n => z n (S n),fun n => (S n).val,rfl,fun n => (S n).property,
    fun n => he n (S n),fun n => hz n (S n),fun n => hr n (S n)⟩

theorem ClubScoreTower.nested (w : ClubScoreTower k E P s W)
    (h : m ≤ n) (i : Point δ) : W n i ⊆ W m i := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact (w.shrink _ i).trans ih

end InfinitaryCombinatorics.PCF
