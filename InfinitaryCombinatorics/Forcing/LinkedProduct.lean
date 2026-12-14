import InfinitaryCombinatorics.Forcing.FilterLinked

/-! The same ultrafilter can be used in every coordinate of a finite
product. Intersect the finitely many sets of compatible indices. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

open Filter

variable {I : Type} {P : I → Type} [∀ i, Preorder (P i)]

theorem UFLinked.pi [Finite I] {A : ∀ i, Set (P i)} (link : ∀ i, UFLinked (A i)) :
    UFLinked {p : ∀ i, P i | ∀ i, p i ∈ A i} := by
  intro D free p hp
  choose r hr using fun i => link i D free (fun n => p n i) (fun n => hp n i)
  refine ⟨r,fun q l => ?_⟩
  have ev : ∀ᶠ n in D, ∀ i, Compatible (q i) (p n i) :=
    eventually_all.mpr (fun i => (hr i (q i) (l i)).eventually)
  refine (ev.mono ?_).frequently
  intro n hn
  choose t hq hp' using hn
  exact ⟨t,hq,hp'⟩

theorem SigmaFrechetLinked.cover (h : ∀ i, SigmaFrechetLinked (P i)) :
    ∃ A : ∀ i, ℕ → Set (P i), (∀ i j, UFLinked (A i j)) ∧
      ∀ i (p : P i), ∃ j, p ∈ A i j := by
  choose A link cover using h
  refine ⟨A,fun i j => ?_,cover⟩
  have sig : SigmaFrechetLinked (P i) := ⟨A i,link i,cover i⟩
  have cc : CCC (P i) := (sig.knaster_at isRegular_aleph_one aleph0_lt_aleph_one).knaster.ccc
  exact cc.uf_iff_frechet.mpr (link i j)

theorem SigmaFrechetLinked.pi [Finite I] (h : ∀ i, SigmaFrechetLinked (P i)) :
    SigmaFrechetLinked (∀ i, P i) := by
  obtain ⟨A,link,cover⟩ := SigmaFrechetLinked.cover h
  obtain ⟨f,sur⟩ := exists_surjective_nat (I → ℕ)
  refine ⟨fun j => {p | ∀ i, p i ∈ A i (f j i)},
    fun j => (UFLinked.pi (A := fun i => A i (f j i)) (fun i => link i _)).frechet,?_⟩
  intro p
  choose g hg using fun i => cover i (p i)
  obtain ⟨n,hn⟩ := sur g
  exact ⟨n,fun i => (congrFun hn i).symm ▸ hg i⟩


end InfinitaryCombinatorics.Forcing
