import InfinitaryCombinatorics.MAD.CommonPositiveExtension

/-!
# Exactly when one target admits continuum many common solutions

To get another solution, avoid all the solutions already counted.
The positive traces must survive in the full generated ideals for this
argument. In the reverse direction a finite support bounds the entire
set of solutions, independently of the size of the request.
-/

namespace InfinitaryCombinatorics.MADTheory.CommonPositiveFamily
open Set Cardinal SetIdeal Invariants FSigmaRequest

variable {I : Type} {J : I → SetIdeal ℕ} {A : Set (Set ℕ)}
    {X : Set ℕ} {E : Set FSigmaRequest}

theorem many (h : CommonPositiveFamily J A)
    (pc : pseudoIntersectionNumber = 𝔠) (size : #I < 𝔠)
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i))
    (few : #E < 𝔠) (ready : Ready J A X E) :
    #{a ∈ A | Solves X E a} = 𝔠 := by
  let B := {a ∈ A | Solves X E a}
  refine le_antisymm ?_ (le_of_not_gt fun small => ?_)
  · simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le B
  obtain ⟨Z,sub,thin,live⟩ := ready.thin h.ordinary.2 (B := B) (fun _ m => m.1)
    (small.trans_eq pc.symm) (size.trans_eq pc.symm) ad fs (few.trans_eq pc.symm)
  obtain ⟨a,m,inc,hit⟩ := h.answer Z E (few.trans_eq pc.symm) live
  have mem : a ∈ B := ⟨m,inc.trans sub,hit⟩
  exact h.ordinary.2.1 a m ((thin a mem).subset fun _ z => ⟨inc z,z⟩)

theorem ready_of_infinite (h : CommonPositiveFamily J A)
    (inf : {a ∈ A | Solves X E a}.Infinite) : Ready J A X E := by
  constructor
  · intro i sm
    apply inf
    apply ((h.modulo i).supportMod_finite (s := X) sm).subset
    intro a ha
    exact ⟨ha.1,fun small =>
      (h.modulo i).1 _ ha.1 ((J i).subset_small small fun _ m => ⟨ha.2.1 m,m⟩)⟩
  intro t mem sm
  have ad := adMod_active t.ad h.ordinary.2
  rw [← generatedMod_active t.ideal A] at sm
  have fin := ad.supportMod_finite (s := t.target ∩ X) sm
  rw [supportMod_active] at fin
  apply inf
  apply fin.subset
  intro a ha
  exact ⟨ha.1,fun small => ha.2.2 t mem
    (t.ideal.subset_small small fun _ m => ⟨⟨m.1,ha.2.1 m.2⟩,m.2⟩)⟩

theorem ready_iff_many (h : CommonPositiveFamily J A)
    (pc : pseudoIntersectionNumber = 𝔠) (size : #I < 𝔠)
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i)) (few : #E < 𝔠) :
    Ready J A X E ↔ #{a ∈ A | Solves X E a} = 𝔠 :=
  ⟨h.many pc size ad fs few,fun card =>
    h.ready_of_infinite (aleph0_le_mk_set.mp (card.symm ▸ aleph0_le_continuum))⟩

theorem finite_or_continuum (h : CommonPositiveFamily J A)
    (pc : pseudoIntersectionNumber = 𝔠) (size : #I < 𝔠)
    (ad : ∀ i, Admissible (J i)) (fs : ∀ i, FSigma (J i))
    (X : Set ℕ) (few : #E < 𝔠) :
    {a ∈ A | Solves X E a}.Finite ∨ #{a ∈ A | Solves X E a} = 𝔠 :=
  (Set.finite_or_infinite _).imp_right fun inf =>
    h.many pc size ad fs few (h.ready_of_infinite inf)

end InfinitaryCombinatorics.MADTheory.CommonPositiveFamily
