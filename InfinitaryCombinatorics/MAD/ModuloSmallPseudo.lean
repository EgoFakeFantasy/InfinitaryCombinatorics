import InfinitaryCombinatorics.MAD.ModuloPseudo
import InfinitaryCombinatorics.MAD.ModuloPPlus
import InfinitaryCombinatorics.MAD.Happy
import InfinitaryCombinatorics.Invariants.CategoryBounds
import InfinitaryCombinatorics.Invariants.Groupwise
import InfinitaryCombinatorics.Invariants.Tower

/-!
# Positive pseudointersections for a generated ideal below 𝔭

A generator persists if every finite intersection is positive on it.
After deleting finitely many persistent generators, an ordinary positive
pseudointersection for the base ideal suffices. If there are infinitely
many persistent generators, diagonalize separately on countably many
of them and use 𝔭 ≤ 𝔟 to truncate all the rows simultaneously.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)} {I : Type} {Y Z : Set ℕ}

/-- A literal common restriction and finitely many almost restrictions. -/
theorem almostSubset_finite_constraints (sub : Z ⊆ Y) {T : I → Set ℕ}
    {s : Set I} (fin : s.Finite) (below : ∀ i ∈ s, AlmostSubset Z (T i)) :
    AlmostSubset Z {k ∈ Y | ∀ i ∈ s, k ∈ T i} := by
  have h : (⋃ i ∈ s, Z \ T i).Finite := fin.biUnion below
  apply h.subset
  rintro k ⟨mem,out⟩
  by_contra miss
  exact out ⟨sub mem,fun i hi => of_not_not fun hn =>
    miss (mem_iUnion₂.mpr ⟨i,hi,mem,hn⟩)⟩

/-- No cardinal bound on the adjoined family is needed. Only the number
of constraints in the centered system is bounded by 𝔭. -/
theorem ADMod.positive_pseudo_of_lt_p (ha : ADMod J A) (hj : Admissible J)
    (hf : FSigma J) (size : #I < pseudoIntersectionNumber) (T : I → Set ℕ)
    (center : ∀ s : Set I, s.Finite →
      Positive (generatedMod J A) {k ∈ Y | ∀ i ∈ s, k ∈ T i}) :
    ∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧ ∀ i, AlmostSubset Z (T i) := by
  let U (s : Set I) := {k ∈ Y | ∀ i ∈ s, k ∈ T i}
  let F := {a ∈ A | ∀ s : Set I, s.Finite → Positive J (U s ∩ a)}
  rcases F.finite_or_infinite with fin | inf
  · have c (s : Set I) (hs : s.Finite) :
        Positive J {k ∈ Y \ ⋃₀ F | ∀ i ∈ s, k ∈ T i} := by
      intro small
      apply center s hs
      exact (generatedMod_small J A (U s)).mpr ⟨F,fin,fun _ h => h.1,
        J.subset_small small fun _ m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩⟩
    obtain ⟨Z,sub,pos,below⟩ := hf.positive_pseudo_of_lt_p size T c
    have zy : Z ⊆ Y := sub.trans sdiff_subset
    refine ⟨Z,zy,?_,below⟩
    intro small
    apply pos
    apply J.subset_small (ha.supportMod_covers (s := Z) small)
    intro x hx
    refine ⟨hx,?_⟩
    rintro ⟨a,hit,_⟩
    have mem : a ∈ F := by
      refine ⟨hit.1,fun s hs => hit.2.mono_almost hj ?_⟩
      have al : AlmostSubset Z (U s) :=
        almostSubset_finite_constraints zy hs (fun i _ => below i)
      exact al.subset fun _ m => ⟨m.1.1,fun n => m.2 ⟨n,m.1.2⟩⟩
    exact hit.2 (J.subset_small J.empty_small fun _ m => (sub m.1).2 ⟨a,mem,m.2⟩)
  · let e : ℕ ↪ F := inf.natEmbedding F
    have c (j : ℕ) (s : Set I) (hs : s.Finite) :
        Positive J {k ∈ Y ∩ (e j).val | ∀ i ∈ s, k ∈ T i} :=
      fun small => (e j).property.2 s hs
        (J.subset_small small fun _ m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩)
    choose W sub pos below using fun j => hf.positive_pseudo_of_lt_p size T (c j)
    have sm := size.trans_le (tower_bounds.1.trans
      (tower_bounds.2.trans distributivity_le_bounding))
    choose g bound using fun (i : I) (j : ℕ) => (below j i).bddAbove
    obtain ⟨f,dom⟩ := Cichon.bound_family sm g
    let R (j : ℕ) := W j \ Iic (f j)
    refine ⟨⋃ j, R j,iUnion_subset fun j => sdiff_subset.trans
      ((sub j).trans inter_subset_left),?_,?_⟩
    · intro small
      have inj : Function.Injective (fun j => (e j).val) :=
        Subtype.val_injective.comp e.injective
      apply infinite_range_of_injective inj
      apply (ha.supportMod_finite (s := ⋃ j, R j) small).subset
      rintro _ ⟨j,rfl⟩
      refine ⟨(e j).property.1,(pos j).mono_almost hj ?_⟩
      apply (finite_Iic (f j)).subset
      exact fun _ m => of_not_not fun out =>
        m.2 ⟨mem_iUnion.mpr ⟨j,m.1,out⟩,(sub j m.1).2⟩
    · intro i
      obtain ⟨N,hN⟩ := dom i
      have first : (⋃ j ∈ Iio N, W j \ T i).Finite :=
        (finite_Iio N).biUnion fun j _ => below j i
      apply first.subset
      rintro x ⟨mem,out⟩
      obtain ⟨j,hj'⟩ := mem_iUnion.mp mem
      have lt : j < N := lt_of_not_ge fun ge =>
        hj'.2 ((show x ≤ g i j from bound i j ⟨hj'.1,out⟩).trans (hN j ge))
      exact mem_iUnion₂.mpr ⟨j,lt,hj'.1,out⟩

end InfinitaryCombinatorics.MADTheory
