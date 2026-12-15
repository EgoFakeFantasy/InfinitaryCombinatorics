import InfinitaryCombinatorics.MAD.KatetovStar
import InfinitaryCombinatorics.MAD.KatetovRefinement

/-! Hrušák–García Ferreira, Theorem 5.3(3), using the *raw*
single-row test in the incomparability conclusion. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants SetIdeal

theorem katetov_star_antichain {A : Set (Set ℕ)} (ha : MAD A) :
    ∃ E : Set (Set (Set ℕ)), #E = 𝔠 ∧ E.Pairwise (fun U V => ¬ KatetovStar U V) ∧
      ∀ U ∈ E, MAD U ∧ ⋃₀ U = Set.univ ∧ #U = 𝔠 ∧ InjectiveStar U A := by
  classical
  obtain ⟨S,sz,sep,p⟩ := katetov_antichain_below ha
  choose F m e c l r using fun i : S => star_cover (p i.val i.property).1
  have ne (i j : S) (u : i ≠ j) : ¬ KatetovStar (F i) (F j) := by
    intro h
    have n := sep i.property j.property (fun t => u (Subtype.ext t))
    exact n.1 (((l i).katetov.trans (h.katetov (c i))).trans (r j).katetov)
  have inj : Function.Injective F := by
    intro i j h
    by_contra d
    apply ne i j d
    rw [h]
    exact (RowRefines.injectiveStar (fun a hu => ⟨a,hu,Subset.rfl⟩)).star
  refine ⟨range F,(mk_range_eq F inj).trans sz,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    exact ne i j (fun t => h (congrArg F t))
  rintro _ ⟨i,rfl⟩
  obtain ⟨_,eq,h,_⟩ := p _ i.property
  exact ⟨m i,c i,(e i).trans eq,(r i).trans h.injectiveStar⟩

end InfinitaryCombinatorics.MADTheory
