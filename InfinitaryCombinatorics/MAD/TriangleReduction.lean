import InfinitaryCombinatorics.MAD.TrianglePlacement
import InfinitaryCombinatorics.MAD.TriangleColumns
import InfinitaryCombinatorics.MAD.DistinctImages
import InfinitaryCombinatorics.MAD.FiniteGrowth

/-!
# One triangular test for all small AD families

For a positive domain, put each triangular row into a single block
of a strictly increasing subsequence. Every set small modulo the
whole family has small preimage in the same triangular ideal.
-/

namespace InfinitaryCombinatorics.SetIdeal.Triangular
open Set

def support : Set ℕ := ⋃ k, C k

theorem outside_small : W.Small (· ∈ supportᶜ) := by
  unfold W
  refine MADTheory.le_generatedMod _ _ _ ⟨0,fun k => ?_⟩
  have empty : supportᶜ ∩ C k = ∅ := eq_empty_of_forall_notMem fun _ m =>
    m.1 (mem_iUnion.mpr ⟨k,m.2⟩)
  change (supportᶜ ∩ C k).encard ≤ _
  simp [empty]

theorem small_of_on {s t : Set ℕ} (h : W.Small (· ∈ s)) (sub : t ∩ support ⊆ s) :
    W.Small (· ∈ t) :=
  W.subset_small (W.union_small h outside_small) fun _ m =>
    or_iff_not_imp_right.mpr fun n => sub ⟨m,not_not.mp n⟩

end InfinitaryCombinatorics.SetIdeal.Triangular

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal Cardinal

variable {C : ℕ → Set ℕ} {A : Set (Set ℕ)} {Y : Set ℕ}

theorem triangle_reduction (ha : ADFamily A) (size : #A < almostDisjointnessNumber)
    (split : #A < R0.splittingNumber) (hc : ∀ n, (C n).Finite)
    (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (pos : Positive (generatedMod (blockWidth C) A) Y) :
    ∃ (r : ℕ → ℕ) (u : ℕ → ℕ), StrictMono r ∧
      (∀ k i : ℕ, i ≤ k → u (Nat.pair k i) ∈ Y ∩ C (r k)) ∧
      Triangular.support.InjOn u ∧
      KatetovMap (generatedMod (blockWidth C) A) Triangular.W u := by
  obtain ⟨E,inf,_,large,stable⟩ := stable_widths ha size split hc dis pos
  let F := {a ∈ A | grows C (Y ∩ a) E}
  rcases F.finite_or_infinite with fin|many
  · obtain ⟨U,sub,wide,reduce⟩ := finite_growth_remainder hc dis
      (large E Subset.rfl inf) stable fin
    obtain ⟨r,u,rise,lands,mono⟩ := place_wide hc dis wide
    refine ⟨r,u,rise,fun k i h => ⟨sub (lands k i h).1,(lands k i h).2⟩,mono,?_⟩
    intro s small
    have base := triangle_map (C := C) (r := r) mono (fun k i h => (lands k i h).2)
    apply Triangular.small_of_on (base _ (reduce s small))
    rintro t ⟨ht,supp⟩
    obtain ⟨k,i,le,rfl⟩ := mem_iUnion.mp supp
    exact ⟨ht,(lands k i le).1⟩
  let e := many.natEmbedding F
  let L (i : ℕ) := (e i).val
  have inj : Function.Injective L := Subtype.val_injective.comp e.injective
  have mem (i) : L i ∈ A := (e i).property.1
  have grow (i) : grows C (Y ∩ L i) E := (e i).property.2
  have orth (i j) (ne : i ≠ j) : (id '' L i ∩ id '' L j).Finite := by
    rw [image_id,image_id]
    exact ha.2 _ (mem i) _ (mem j) (fun eq => ne (inj eq))
  have ft : FiniteToOne (id : ℕ → ℕ) := fun _ h => h
  obtain ⟨B,sub,sep,hit⟩ := disjoint_image_thinning ft (locallyFinite_of_disjoint dis) orth grow
  have apart : Pairwise (fun i j => Disjoint (B i) (B j)) :=
    fun _ _ ne => by simpa only [image_id] using sep ne
  obtain ⟨r,u,rise,_,lands,mono⟩ := place_triangle dis apart inf hit
  refine ⟨r,u,rise,fun k i h => ⟨(sub i (lands k i h).1).1,(lands k i h).2⟩,mono,?_⟩
  exact katetovMap_from_generatedMod_iff.mpr
    ⟨triangle_map (r := r) mono (fun k i h => (lands k i h).2),
     triangle_columns ha inj mem mono (fun k i h => (sub i (lands k i h).1).2)⟩

end InfinitaryCombinatorics.MADTheory.BlockRows
