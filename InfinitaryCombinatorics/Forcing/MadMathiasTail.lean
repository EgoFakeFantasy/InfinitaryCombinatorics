import InfinitaryCombinatorics.Forcing.DisjointBlockNames
import InfinitaryCombinatorics.Forcing.MadMathiasFilter
import InfinitaryCombinatorics.Filters.Points

/-!
# Hurewicz Mathias forcing preserves tail block-splitting

Brendle, Guzmán, Hrušák and Raghavan, Proposition 56. The index
obtained below is in the ground model and works simultaneously
on the whole Boolean condition. This is not merely preservation
of splitting of names for single subsets.
-/
namespace InfinitaryCombinatorics.Forcing.MadMathias.Tail
open Set SetIdeal Invariants Cardinal MADTheory.TailBlocks

variable {A : Set (Set ℕ)} {X : Finset ℕ → Completion (Poset A univ)}
  {b : Completion (Poset A univ)} {D : Set ℕ}

/-- One ground partition works for every condition below b. -/
theorem windows (proper : ¬ InIdeal A univ) (h : FinHurewicz (generatedIdeal A))
    (inf : Many X b univ) (sep : Separate X b) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ p : Poset A univ, cone p ≤ b →
      ∃ N, ∀ n ≥ N, ∃ u : Finset ℕ, u.Nonempty ∧
        (u : Set ℕ) ⊆ Ico (f n) (f (n+1)) ∧ cone p ⊓ X u ≠ ⊥ := by
  choose g hg using stem_bound proper h (width_partition inf sep)
  obtain ⟨r,hr⟩ := countable_functions_bounded (countable_range g)
  obtain ⟨f,hf,_,step⟩ := thin_gaps (infinite_univ : (univ : Set ℕ).Infinite) r
  refine ⟨f,hf,fun p pb => ?_⟩
  obtain ⟨N,hN⟩ := hg p.stem p rfl
  obtain ⟨M,hM⟩ := hr _ (mem_range_self p.stem)
  refine ⟨max N M,fun n hn => ?_⟩
  have le := hn.trans (hf.id_le n)
  obtain ⟨m,mg,hit⟩ := hN _ ((le_max_left _ _).trans le)
  obtain ⟨u,hu,um,hX⟩ := possible_width pb hit
  have mlt := (mg.trans (hM _ ((le_max_right _ _).trans le))).trans_lt (step n)
  exact ⟨u,hu.1,fun _ a => ⟨hu.2 _ a,(um _ a).trans_lt mlt⟩,hX⟩

theorem many_of_windows {f : ℕ → ℕ} (hf : StrictMono f)
    (hw : ∀ p : Poset A univ, cone p ≤ b →
      ∃ N, ∀ n ≥ N, ∃ u : Finset ℕ, u.Nonempty ∧
        (u : Set ℕ) ⊆ Ico (f n) (f (n+1)) ∧ cone p ⊓ X u ≠ ⊥)
    (hi : ∀ n, ∃ k ≥ n, Ico (f k) (f (k+1)) ⊆ D) : Many X b D := by
  intro K
  let E := {u : Finset ℕ // u ∉ K ∧ (u : Set ℕ) ⊆ D}
  let v := ⨆ u : E, X u.val
  change b ≤ v
  rw [← compl_compl v,le_compl_iff_disjoint_right]
  apply disjoint_iff.mpr
  by_contra bad
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := cone_dense.2 _ bad
  obtain ⟨N,hN⟩ := hw p (hp.trans inf_le_left)
  obtain ⟨M,hM⟩ := (K.finite_toSet.biUnion (fun u _ => u.finite_toSet)).bddAbove
  obtain ⟨k,kn,sub⟩ := hi (max N (M+1))
  obtain ⟨u,hu,us,hit⟩ := hN k ((le_max_left _ _).trans kn)
  have out : u ∉ K := by
    intro m
    obtain ⟨x,hx⟩ := hu
    have l : x ≤ M := hM (mem_iUnion₂.mpr ⟨u,m,hx⟩)
    exact Nat.not_succ_le_self _ ((le_max_right _ _).trans
      (kn.trans ((hf.id_le _).trans ((us hx).1.trans l))))
  have low : X u ≤ v := le_iSup (fun w : E => X w.val) ⟨u,out,us.trans sub⟩
  exact hit ((le_compl_iff_disjoint_right.mp (hp.trans inf_le_right)).mono_right low).eq_bot

def Preserves (A : Set (Set ℕ)) (S : Index → Set ℕ) : Prop :=
  ∀ (X : Finset ℕ → Completion (Poset A univ)) (b : Completion (Poset A univ)),
    Many X b univ → Separate X b →
    ∃ i, ∀ j > i, Many X b (S j) ∧ Many X b (S j)ᶜ

theorem preserves (proper : ¬ InIdeal A univ) (h : FinHurewicz (generatedIdeal A))
    {S : Index → Set ℕ} (hs : MADTheory.TailBlocks.Tail S) : Preserves A S := by
  intro X b inf sep
  obtain ⟨f,hf,hw⟩ := windows proper h inf sep
  obtain ⟨i,hi⟩ := interval_hits hf S hs
  exact ⟨i,fun j ji => ⟨many_of_windows hf hw (hi j ji _ (mem_insert _ _)),
    many_of_windows hf hw (hi j ji _ (by simp))⟩⟩

/-- Proposition 56, for the actual Hurewicz property of the Cantor codes
and the Mathias order of all dual reservoirs of the given ideal. -/
theorem ideal_preserves {J : SetIdeal ℕ} (adm : Admissible J) (h : HurewiczCodes J)
    {S : Index → Set ℕ} (hs : MADTheory.TailBlocks.Tail S) :
    ChainCondition ℵ₁ (Completion (Poset (smallFamily J) univ)) ∧
    Preserves (smallFamily J) S := by
  have e : generatedIdeal (smallFamily J) = J := generated_small (fun _ f => adm.finite_small f)
  refine ⟨ccc _ _,preserves ?_ ?_ hs⟩
  · change ¬ (generatedIdeal (smallFamily J)).Small (· ∈ (univ : Set ℕ))
    rw [e]
    exact adm.1
  rw [e]
  exact (hurewiczCodes_iff adm.1).mp h

/-- Simultaneous conclusions for the Mathias order of the MAD ideal,
not the forcing with arbitrary positive reservoirs. -/
theorem ss_preserves (ha : R0.AlmostDisjoint A) (h : SS A)
    {S : Index → Set ℕ} (hs : MADTheory.TailBlocks.Tail S) :
    Preserves A S ∧ InfiniteName (value A univ) ∧
    (⨅ a : A, finiteOn (value A univ) a.val) = ⊤ :=
  ⟨preserves (ideal_proper_of_infinite_ad ha) (h.finHurewicz ha.2) hs,
    (ss_preserves_and_destroys ha h).2.2.2⟩

end InfinitaryCombinatorics.Forcing.MadMathias.Tail
