import InfinitaryCombinatorics.MAD.TriangleReduction
import InfinitaryCombinatorics.MAD.Escape

/-!
# Copies below the triangular ideal

The zeroth column is an infinite small set. Reserving that column
lets us turn an injection on the triangle into a total injection
without changing the map on the remaining triangular points.
-/

namespace InfinitaryCombinatorics.SetIdeal.Triangular
open Set
open scoped Cardinal

private theorem zero_column_small : W.Small (· ∈ (A 1)ᶜ) := by
  unfold W
  exact MADTheory.le_generatedMod _ _ _ (compl_small 1)

private theorem zero_column_infinite : (A 1)ᶜ.Infinite := by
  have inj : Function.Injective (fun n => Nat.pair n 0) :=
    fun _ _ eq => (Nat.pair_eq_pair.mp eq).1
  apply (infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  simp [A]

theorem copyBelow_of_on {J : SetIdeal ℕ} {u : ℕ → ℕ}
    (inj : support.InjOn u) (m : KatetovMap J W u) : CopyBelow J W := by
  classical
  let keep := support ∩ A 1
  let f (x : ℕ) := if x ∈ keep then x else Nat.pair x 0
  have into (x) : f x ∈ support := by
    unfold f
    split
    · exact ‹x ∈ keep›.1
    · exact mem_iUnion.mpr ⟨x,0,Nat.zero_le x,rfl⟩
  have one : Function.Injective f := by
    intro x y eq
    unfold f at eq
    split_ifs at eq with hx hy hy
    · exact eq
    · have bad : Nat.pair y 0 ∈ A 1 := eq ▸ hx.2
      simp [A] at bad
    · have bad : Nat.pair x 0 ∈ A 1 := eq.symm ▸ hy.2
      simp [A] at bad
    · exact (Nat.pair_eq_pair.mp eq).1
  have total : Function.Injective (u ∘ f) :=
    fun x y h => one (inj (into x) (into y) h)
  have pull : KatetovMap J W (u ∘ f) := by
    intro s hs
    apply small_of_on (s := (u ⁻¹' s) ∪ (A 1)ᶜ) (W.union_small (m s hs) zero_column_small)
    rintro x ⟨hit,supp⟩
    by_cases a : x ∈ A 1
    · left
      change u (f x) ∈ s at hit
      rwa [show f x = x from ite_eq_left (show x ∈ keep from ⟨supp,a⟩)] at hit
    · exact Or.inr a
  exact pull.copyBelow total zero_column_small zero_column_infinite

/-- Below the almost disjointness number, an ordinary positive restriction
contains an infinite set orthogonal to all the generators. Its enumeration
pulls every small set back to a finite set. -/
theorem ordinary_copy {A : Set (Set ℕ)} (ha : ADFamily A)
    (size : #A < MADTheory.almostDisjointnessNumber) {Y : Set ℕ} (pos : ¬ InIdeal A Y) :
    CopyBelow ((generatedIdeal A).localize (· ∈ Y)) W := by
  have few : #(MADTheory.traces A Y) < MADTheory.almostDisjointnessNumber :=
    (Cardinal.mk_le_mk_of_subset (show MADTheory.traces A Y ⊆ A from fun _ h => h.1)).trans_lt size
  obtain ⟨b,sub,inf,orth⟩ := MADTheory.escape_of_small_traces ha pos few
  let e := inf.natEmbedding b
  let f (n : ℕ) := (e n).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have pull : KatetovMap ((generatedIdeal A).localize (· ∈ Y)) W f := by
    intro s hs
    have fin : (b ∩ (s ∩ Y)).Finite :=
      MADTheory.orthogonal_generated_iff.mpr orth (s ∩ Y) hs
    apply admissible_W.finite_small
    exact (fin.preimage inj.injOn).subset fun n h => ⟨(e n).property,h,sub (e n).property⟩
  exact pull.copyBelow inj zero_column_small zero_column_infinite

end InfinitaryCombinatorics.SetIdeal.Triangular
