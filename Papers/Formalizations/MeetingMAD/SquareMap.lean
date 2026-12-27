import Formalizations.MeetingMAD.SmallSquare
import Formalizations.MeetingMAD.SquareDetector
import InfinitaryCombinatorics.MAD.ColumnTests

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate

/-- Image positivity only uses the correct direction of the map ideal. -/
theorem square_image_positive {f : SquarePoint → ℕ} {T : Set SquarePoint}
    (hT : squareIdeal.Positive T) : squareIdeal.Positive (f ⁻¹' (f '' T)) :=
  fun hs => hT (squareIdeal.subset_small hs (fun p hp => ⟨p,hp,rfl⟩))

theorem square_map_positive_diagonal (f : SquarePoint → ℕ) (X : ℕ → Set ℕ)
    (hX : Antitone X) (hp : ∀ n, squareIdeal.Positive (f ⁻¹' X n)) :
    ∃ Y : Set ℕ, squareIdeal.Positive (f ⁻¹' Y) ∧ ∀ n, (Y \ X n).Finite := by
  obtain ⟨T,_,hT,hsub⟩ := actual_square_positive_diagonal (fun n => f ⁻¹' X n) hp
    (fun i j hij => Set.Finite.subset Set.finite_empty (fun p h => (h.2 (hX hij h.1)).elim))
  refine ⟨f '' T,square_image_positive hT,fun n => ?_⟩
  apply ((hsub n).image f).subset
  rintro y ⟨⟨p,hp,rfl⟩,hn⟩
  exact ⟨p,⟨hp,hn⟩,rfl⟩

/-- On a positive restriction, eliminate infinite fibers of a candidate
reduction by an actual source-positive pseudointersection. -/
theorem square_map_finite_fibers (f : SquarePoint → ℕ) (X : Set ℕ)
    (hX : squareIdeal.Positive (f ⁻¹' X))
    (hsmall : ∀ x : ℕ, squareIdeal.Small (fun p => f p ∈ ({x} : Set ℕ))) :
    ∃ Q ⊆ f ⁻¹' X, squareIdeal.Positive Q ∧
      ∀ W : Set ℕ, W.Finite → (Q ∩ f ⁻¹' W).Finite := by
  let A : ℕ → Set SquarePoint := fun n => f ⁻¹' X ∩ {p | n ≤ f p}
  have hpos (n : ℕ) : squareIdeal.Positive (A n) := by
    intro hbad
    have hs := squarePull_finite_small (Q := (Set.univ : Set SquarePoint)) (f := f)
      (fun x => squareIdeal.subset_small (hsmall x) (fun p h => h.2))
      (finite_Iio n)
    apply hX
    apply squareIdeal.subset_small (squareIdeal.union_small hbad hs)
    intro p hp
    by_cases hn : n ≤ f p
    · exact Or.inl ⟨hp,hn⟩
    · exact Or.inr ⟨Set.mem_univ _,lt_of_not_ge hn⟩
  obtain ⟨Q,hQ,hposQ,hsub⟩ := actual_square_positive_diagonal A hpos
    (fun i j hij => Set.Finite.subset Set.finite_empty (fun p h =>
      (h.2 ⟨h.1.1,hij.trans h.1.2⟩).elim))
  refine ⟨Q,hQ.trans inter_subset_left,hposQ,fun W hW => ?_⟩
  obtain ⟨M,hM⟩ := hW.bddAbove
  exact (hsub (M+1)).subset (fun p hp => ⟨hp.1,fun h => by
    have hle := hM hp.2
    have hgt : M+1 ≤ f p := h.2
    omega⟩)

theorem square_map_small_escape (f : SquarePoint → ℕ) (X : Set ℕ)
    (hX : squareIdeal.Positive (f ⁻¹' X)) (F : Set (Set ℕ))
    (hb : #F < boundingNumber) (hs : #F < R0.splittingNumber)
    (hsmall : ∀ W ∈ F, squareIdeal.Small (fun p => f p ∈ X ∩ W)) :
    ∃ Y ⊆ X, squareIdeal.Positive (f ⁻¹' Y) ∧ ∀ W ∈ F, (Y ∩ W).Finite := by
  let G := (fun W : Set ℕ => squarePull (f ⁻¹' X) f W) '' F
  have hG : ∀ A ∈ G, squareIdeal.Small (fun p => p ∈ A) := by
    rintro _ ⟨W,hW,rfl⟩
    exact hsmall W hW
  obtain ⟨T,hT,hp,ha⟩ := actual_square_small_family_escape (f ⁻¹' X) hX G
    (mk_image_le.trans_lt hb) (mk_image_le.trans_lt hs) hG
  refine ⟨f '' T,?_,square_image_positive (f := f) hp,fun W hW => ?_⟩
  · intro y hy
    obtain ⟨p,hpt,heq⟩ := hy
    rw [← heq]
    exact hT hpt
  · apply ((ha _ ⟨W,hW,rfl⟩).image f).subset
    rintro y ⟨⟨p,hp,rfl⟩,hy⟩
    exact ⟨p,⟨hp,hT hp,hy⟩,rfl⟩

theorem square_map_directed_escape (f : SquarePoint → ℕ) (X : Set ℕ)
    (hX : squareIdeal.Positive (f ⁻¹' X))
    (hf : ∀ x : ℕ, squareIdeal.Small (fun p => f p ∈ ({x} : Set ℕ)))
    (F : Set (Set ℕ))
    (hF : ∀ a : ℕ → Set ℕ, (∀ n, a n ∈ F) → ∃ W ∈ F, ∀ n, (a n \ W).Finite)
    (hsmall : ∀ W ∈ F, squareIdeal.Small (fun p => f p ∈ X ∩ W)) :
    ∃ Y ⊆ X, squareIdeal.Positive (f ⁻¹' Y) ∧ ∀ W ∈ F, (Y ∩ W).Finite := by
  obtain ⟨Q,hQ,hpQ,hfin⟩ := square_map_finite_fibers f X hX hf
  let G := (fun W : Set ℕ => squarePull Q f W) '' F
  have hG : ∀ A ∈ G, squareIdeal.Small (fun p => p ∈ A) := by
    rintro _ ⟨W,hW,rfl⟩
    exact squareIdeal.subset_small (hsmall W hW) (fun p hp => ⟨hQ hp.1,hp.2⟩)
  have hdG : ActualDirected G := by
    intro a ha
    choose b hb he using ha
    obtain ⟨W,hW,hup⟩ := hF b hb
    refine ⟨squarePull Q f W,⟨W,hW,rfl⟩,fun n => ?_⟩
    rw [← he n]
    exact (hfin (b n \ W) (hup n)).subset (fun p hp =>
      ⟨hp.1.1,hp.1.2,fun h => hp.2 ⟨hp.1.1,h⟩⟩)
  obtain ⟨T,hT,hp,ha⟩ := actual_square_robust_escape Q hpQ G hdG hG
  refine ⟨f '' T,?_,square_image_positive (f := f) hp,fun W hW => ?_⟩
  · intro y hy
    obtain ⟨p,hpt,heq⟩ := hy
    rw [← heq]
    exact hQ (hT hpt)
  · apply ((ha _ ⟨W,hW,rfl⟩).image f).subset
    rintro y ⟨⟨p,hp,rfl⟩,hy⟩
    exact ⟨p,⟨hp,hT hp,hy⟩,rfl⟩

/-- Actual finite square witnesses fit in one bounded physical row. If a
countable table is positive and every individual cell is small, an
unbounded-family band captures arbitrarily high complete square witnesses. -/
theorem square_map_head_capture (f : SquarePoint → ℕ) (F : BIndex → ℕ → ℕ)
    (unb : ShelahPlate.Unbounded F) (R : ℕ → Set ℕ) (X : Set ℕ)
    (hp : squareIdeal.Positive (f ⁻¹' (X ∩ ⋃ n, R n)))
    (hs : ∀ n, squareIdeal.Small (fun p => f p ∈ X ∩ R n)) :
    ∃ k, squareIdeal.Positive (f ⁻¹' (X ∩ band R (F k))) := by
  classical
  let A : ℕ → Set SquarePoint := fun n => f ⁻¹' (X ∩ ⋃ i ≥ n, R i)
  have hheads (n : ℕ) : squareIdeal.Small (fun p => f p ∈ X ∩ ⋃ i < n, R i) := by
    induction n with
    | zero =>
      apply squareIdeal.subset_small squareIdeal.empty_small
      rintro p ⟨_,h⟩
      obtain ⟨i,hi,_⟩ := Set.mem_iUnion₂.mp h
      exact (Nat.not_lt_zero _ hi).elim
    | succ n ih =>
      apply squareIdeal.subset_small (squareIdeal.union_small ih (hs n))
      rintro p ⟨hx,hy⟩
      obtain ⟨i,hi,hR⟩ := Set.mem_iUnion₂.mp hy
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact Or.inl ⟨hx,Set.mem_iUnion₂.mpr ⟨i,hlt,hR⟩⟩
      · exact Or.inr ⟨hx,hR⟩
  have hA (n : ℕ) : squareIdeal.Positive (A n) := by
    intro hbad
    apply hp
    apply squareIdeal.subset_small (squareIdeal.union_small (hheads n) hbad)
    rintro p ⟨hx,hy⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
    by_cases h : i < n
    · exact Or.inl ⟨hx,Set.mem_iUnion₂.mpr ⟨i,h,hi⟩⟩
    · exact Or.inr ⟨hx,Set.mem_iUnion₂.mpr ⟨i,le_of_not_gt h,hi⟩⟩
  have hex (j : ℕ) : ∃ n ≥ j, ∃ k > j, HasSquare n k (trace SquareDomain (A j) n) :=
    (squarePositive_iff_not_small _).2 (hA j) j j
  choose n hn k hk hlev using hex
  let P : ℕ → Set SquarePoint := fun j => {p ∈ A j | p.val.1 = n j}
  have hfin (j : ℕ) : (P j).Finite :=
    (finite_tag_prefix squareDomain_finite (n j+1)).subset (fun p h => by
      change p.val.1 < n j+1
      rw [h.2]; omega)
  have hbnd (j : ℕ) : ∃ M, ∀ p ∈ P j, f p ≤ M := by
    obtain ⟨M,hM⟩ := ((hfin j).image f).bddAbove
    exact ⟨M,fun p hp => hM ⟨p,hp,rfl⟩⟩
  choose g hg using hbnd
  obtain ⟨a,ha⟩ := unb g
  refine ⟨a,?_⟩
  apply (squarePositive_iff_not_small _).1
  intro K N
  have hnot : ∃ j ≥ max K N, g j < F a j := by
    by_contra! h
    apply ha
    exact ⟨max K N,h⟩
  obtain ⟨j,hj,hgt⟩ := hnot
  refine ⟨n j,(le_max_right _ _).trans (hj.trans (hn j)),k j,
    lt_of_le_of_lt ((le_max_left _ _).trans hj) (hk j),(hlev j).mono ?_⟩
  intro t ht
  obtain ⟨hd,hm⟩ := ht
  let p : SquarePoint := ⟨(n j,t),hd⟩
  have hpj : p ∈ P j := ⟨hm,rfl⟩
  obtain ⟨hx,hR⟩ := hm
  obtain ⟨i,hi,hR'⟩ := Set.mem_iUnion₂.mp hR
  exact ⟨hd,hx,i,hR',j,hi,(hg j p hpj).trans hgt.le⟩

end Formalizations.MeetingMAD