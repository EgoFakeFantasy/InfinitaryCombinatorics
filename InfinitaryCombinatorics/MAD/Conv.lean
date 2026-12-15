import Mathlib.Analysis.Real.Cardinality
import InfinitaryCombinatorics.MAD.Bookkeeping
import InfinitaryCombinatorics.MAD.Katetov

/-!
# The ideal conv on rational points of the unit interval

Brendle, Guzmán, Hrušák, Raghavan, arXiv:2206.14936, §4.3.
Use actual rational sequences and real limits. Finite sets of exceptional
points suffice; no restriction on the rate of convergence is imposed.
-/

namespace InfinitaryCombinatorics.MADTheory.Conv
open Set Filter Topology Cardinal

abbrev Point := {q : ℚ // (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1}

noncomputable def val (q : Point) : ℝ := q.val

/-- The generating family consists of ranges, not of codes for sequences. -/
def rows : Set (Set Point) :=
  {s | ∃ u : ℕ → Point, s = range u ∧ ∃ x : ℝ, Tendsto (val ∘ u) atTop (𝓝 x)}

def ideal : SetIdeal Point := generatedIdeal rows

def SparseAt (s : Set Point) (x : ℝ) : Prop :=
  ∃ U ∈ 𝓝 x, (s ∩ val ⁻¹' U).Finite

variable {s t : Set Point} {x y : ℝ}

theorem SparseAt.mono (hs : SparseAt s x) (ht : t ⊆ s) : SparseAt t x := by
  obtain ⟨U,hu,hh⟩ := hs
  exact ⟨U,hu,hh.subset (fun _ h => ⟨ht h.1,h.2⟩)⟩

theorem SparseAt.union (hs : SparseAt s x) (ht : SparseAt t x) : SparseAt (s ∪ t) x := by
  obtain ⟨U,hu,hh⟩ := hs
  obtain ⟨V,hv,hk⟩ := ht
  refine ⟨U ∩ V,inter_mem hu hv,(hh.union hk).subset ?_⟩
  rintro p ⟨hp,h₁,h₂⟩
  exact hp.imp (fun h => ⟨h,h₁⟩) (fun h => ⟨h,h₂⟩)

theorem SparseAt.finite_row {u : ℕ → Point} (hs : SparseAt s x)
    (hu : Tendsto (val ∘ u) atTop (𝓝 x)) : (s ∩ range u).Finite := by
  obtain ⟨U,hU,hb⟩ := hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually (show ∀ᶠ z in 𝓝 x, z ∈ U from hU))
  refine (hb.union ((finite_Iio N).image u)).subset ?_
  rintro _ ⟨hp,i,rfl⟩
  rcases lt_or_ge i N with h|h
  · exact Or.inr ⟨i,h,rfl⟩
  · exact Or.inl ⟨hp,hN _ h⟩

theorem sparseAt_row {u : ℕ → Point} (hu : Tendsto (val ∘ u) atTop (𝓝 y))
    (ne : x ≠ y) : SparseAt (range u) x := by
  obtain ⟨U,V,hu',hv,hd⟩ := t2_separation_nhds ne
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually (show ∀ᶠ z in 𝓝 y, z ∈ V from hv))
  refine ⟨U,hu',((finite_Iio N).image u).subset ?_⟩
  rintro _ ⟨⟨i,rfl⟩,hi⟩
  exact ⟨i,lt_of_not_ge fun hn => disjoint_left.1 hd hi (hN i hn),rfl⟩

/-- Every element of conv has only finitely many accumulation points. -/
theorem sparse_of_small (hs : ideal.Small (· ∈ s)) :
    ∃ F : Set ℝ, F.Finite ∧ ∀ x ∉ F, SparseAt s x := by
  classical
  obtain ⟨D,hD,hsub,hfin⟩ := (show InIdeal rows s from hs)
  have hi : ∃ F : Set ℝ, F.Finite ∧ ∀ x ∉ F, SparseAt (⋃ a ∈ D, a) x := by
    clear hfin
    induction D,hD using Set.Finite.induction_on with
    | empty =>
      exact ⟨∅,finite_empty,fun _ _ => ⟨univ,univ_mem,by simp⟩⟩
    | @insert a D _ _ ih =>
      obtain ⟨F,hf,ht⟩ := ih ((subset_insert _ _).trans hsub)
      obtain ⟨u,eq,y,hy⟩ := hsub (mem_insert _ _)
      rw [biUnion_insert]
      refine ⟨insert y F,hf.insert y,fun x hx => ?_⟩
      rw [mem_insert_iff,not_or] at hx
      exact (eq.symm ▸ sparseAt_row hy hx.1 : SparseAt a x).union (ht x hx.2)
  obtain ⟨F,hf,ht⟩ := hi
  refine ⟨F,hf,fun z hz => ((ht z hz).union ⟨univ,univ_mem,hfin.subset inter_subset_left⟩).mono ?_⟩
  exact fun p hp => or_iff_not_imp_left.2 fun hn => ⟨hp,hn⟩

end InfinitaryCombinatorics.MADTheory.Conv
