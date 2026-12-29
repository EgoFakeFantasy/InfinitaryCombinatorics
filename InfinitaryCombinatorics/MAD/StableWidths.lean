import InfinitaryCombinatorics.MAD.ResidualStep
import InfinitaryCombinatorics.MAD.ResidualDiagonal
import InfinitaryCombinatorics.MAD.BlockMaximality

/-!
# Stable widths on a positive set of rows

Below 𝔞, pass to rows on which every finite removal leaves widths
tending to infinity. Below 𝔰 as well, thin once more to decide the
asymptotic behavior of every individual trace. All infinite further
thinnings still give positive domains.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal Cardinal

variable {C : ℕ → Set ℕ} {A : Set (Set ℕ)} {Y D : Set ℕ}

theorem Residual.positive (res : Residual C A Y D) {E : Set ℕ} (sub : E ⊆ D)
    (inf : E.Infinite) (hc : ∀ n, (C n).Finite) :
    Positive (generatedMod (blockWidth C) A) (domain C Y E) := by
  intro small
  obtain ⟨F,fin,inc,k,bound⟩ := (generatedMod_small _ _ _).mp small
  apply inf
  apply (res F fin inc k).subset
  intro n hn
  have cover : (Y \ ⋃₀ F) ∩ C n ⊆ (domain C Y E \ ⋃₀ F) ∩ C n :=
    fun _ h => ⟨⟨⟨h.1.1,mem_iUnion₂.mpr ⟨n,hn,h.2⟩⟩,h.1.2⟩,h.2⟩
  refine ⟨sub hn,?_⟩
  have fin' : ((Y \ ⋃₀ F) ∩ C n).Finite := (hc n).subset inter_subset_right
  apply (Nat.cast_le (α := ENat)).mp
  rw [fin'.cast_ncard_eq]
  exact (encard_le_encard cover).trans (bound n)

theorem residual_rows (ha : ADFamily A) (size : #A < almostDisjointnessNumber)
    (hc : ∀ n, (C n).Finite) (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (pos : Positive (generatedMod (blockWidth C) A) (domain C Y D)) :
    ∃ S ⊆ D, S.Infinite ∧ Residual C A Y S := by
  have hl := locallyFinite_of_disjoint dis
  by_contra fail
  let P (d : Set ℕ) := d ⊆ D ∧ Positive (generatedMod (blockWidth C) A) (domain C Y d)
  apply fail
  refine residual_diagonal (P := P) ha hc hl ⟨Subset.rfl,pos⟩
    (fun _ h => positive_rows_infinite hc h.2) ?_
  rintro d ⟨inc,large⟩ F fin sub
  have del := positive_rows_delete large fin sub
  rcases residual_or_growth ha size hc hl dis del with
    ⟨S,sd,inf,res⟩ | ⟨e,ea,S,sd,wide,grow⟩
  · exact (fail ⟨S,sd.trans inc,inf,fun G hg ga => (res G hg ga).mono hc
      (fun _ h => ⟨h.1.1,h.2⟩) Subset.rfl⟩).elim
  have fresh : e ∉ F := by
    intro he
    apply positive_rows_infinite hc wide
    apply (grow 0).subset
    intro n hn
    refine ⟨hn,?_⟩
    have empty : ((Y \ ⋃₀ F) ∩ e) ∩ C n = ∅ :=
      eq_empty_of_forall_notMem fun _ h => h.1.1.2 ⟨e,he,h.1.2⟩
    simp [empty]
  refine ⟨e,⟨ea,fresh⟩,S,sd,⟨sd.trans inc,?_⟩,
    grow.mono hc (fun _ m => ⟨m.1.1,m.2⟩) Subset.rfl⟩
  exact fun small => wide ((generatedMod (blockWidth C) A).subset_small small
    fun _ m => ⟨m.1.1,m.2⟩)

/-- A disjoint collection of blocks need not cover Y. The points
missed by all the blocks have width zero. -/
theorem domain_univ_positive (pos : Positive (generatedMod (blockWidth C) A) Y) :
    Positive (generatedMod (blockWidth C) A) (domain C Y univ) := by
  intro small
  have zero : (blockWidth C).Small (· ∈ (Y \ domain C Y univ : Set ℕ)) := by
    refine ⟨0,fun n => ?_⟩
    have empty : (Y \ domain C Y univ) ∩ C n = ∅ :=
      eq_empty_of_forall_notMem fun _ h =>
        h.1.2 ⟨h.1.1,mem_iUnion₂.mpr ⟨n,trivial,h.2⟩⟩
    change ((Y \ domain C Y univ) ∩ C n).encard ≤ (↑(0 : ℕ) : ENat)
    simp [empty]
  let J := generatedMod (blockWidth C) A
  apply pos
  apply J.subset_small (J.union_small (le_generatedMod _ _ _ zero) small)
  exact fun _ m => or_iff_not_imp_right.mpr fun h => ⟨m,h⟩

/-- Each old trace has a bound on all retained rows or tends to infinity.
The bound may depend on the member. All infinite subcollections of the
selected rows remain positive after adjoining the entire family. -/
theorem stable_widths (ha : ADFamily A) (size : #A < almostDisjointnessNumber)
    (split : #A < R0.splittingNumber)
    (hc : ∀ n, (C n).Finite) (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (pos : Positive (generatedMod (blockWidth C) A) Y) :
    ∃ E : Set ℕ, E.Infinite ∧ Residual C A Y E ∧
      (∀ D ⊆ E, D.Infinite → Positive (generatedMod (blockWidth C) A) (domain C Y D)) ∧
      ∀ a ∈ A, grows C (Y ∩ a) E ∨ ∃ r : ℕ, ∀ n ∈ E, (Y ∩ a ∩ C n).ncard ≤ r := by
  obtain ⟨S,_,inf,res⟩ := residual_rows ha size hc dis (domain_univ_positive pos)
  obtain ⟨E,sub,hi,stable⟩ := stabilize_rows (C := C) (Y := Y) split inf
  exact ⟨E,hi,fun F fin fa => (res F fin fa).mono hc Subset.rfl sub,
    fun _ inc h => res.positive (inc.trans sub) h hc,stable⟩

end InfinitaryCombinatorics.MADTheory.BlockRows
