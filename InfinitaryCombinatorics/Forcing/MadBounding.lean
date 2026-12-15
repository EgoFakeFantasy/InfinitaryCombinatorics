import InfinitaryCombinatorics.MAD.Extension
import InfinitaryCombinatorics.Forcing.IdealNames
import InfinitaryCombinatorics.Forcing.Bounding
import InfinitaryCombinatorics.Forcing.Projection

/-!
# Capturing a name by finite blocks

For the single-forcing construction of Guzmán, *There is a ⁺-Ramsey
MAD family*, Lemma 35, a name need only be captured below one stronger
condition. Each hit is localized to a finite ground block. We allow
a changing target at each stage; this is important for controlling
the traces of arbitrary ground branches.
-/
namespace InfinitaryCombinatorics.Forcing.MadBounding

open Set MADTheory
variable {B : Type} [CompleteBooleanAlgebra B] {p : B} {v : ℕ → B} {A : Set (Set ℕ)}

/-- Simultaneously reduce a sequence of countable joins to finite joins,
locally below the given condition. -/
theorem clip (hb : OmegaBounding B) (hp : p ≠ ⊥) (e : ℕ → ℕ → B)
    (h : ∀ i, p ≤ ⨆ n, e i n) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ f : ℕ → ℕ, ∀ i, q ≤ ⨆ n ≤ f i, e i n := by
  have cover (i : ℕ) : (⨆ n, e i n ⊔ pᶜ) = ⊤ := by
    refine top_unique ((sup_compl_eq_top (x := p)).ge.trans (sup_le ?_ ?_))
    · exact (h i).trans (iSup_mono fun n => le_sup_left)
    exact le_iSup_of_le 0 le_sup_right
  choose w bound full dis using fun i => refine_cover _ (cover i)
  obtain ⟨q,l,nz,f,hf⟩ := hb w ⟨full,dis⟩ p hp
  refine ⟨q,l,nz,f,fun i => ?_⟩
  refine (le_inf l (hf i)).trans ?_
  unfold belowAt event
  rw [inf_iSup_eq]
  refine iSup_le fun n => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun hn => le_iSup_of_le n (le_iSup_of_le hn ?_)
  refine (inf_le_inf_left _ (bound i n)).trans ?_
  rw [inf_sup_left,inf_compl_eq_bot,sup_bot_eq]
  exact inf_le_right

/-- Discard finitely many previously scheduled members from an infinite hit. -/
theorem drop {s t : Set ℕ} (hs : p ≤ meetValue v s) (ht : p ≤ finiteOn v t) :
    p ≤ meetValue v (s \ t) := by
  have k := hs.trans (meetValue_mono (v := v)
    (show s ⊆ (s \ t) ∪ t from fun i hi =>
      or_iff_not_imp_right.mpr fun h => ⟨hi,h⟩))
  rw [meetValue_union] at k
  rw [finiteOn_eq] at ht
  refine (le_inf ht k).trans ?_
  rw [inf_sup_left,compl_inf_eq_bot,sup_bot_eq]
  exact inf_le_right

/-- The chosen set is orthogonal not just to the old countable family,
but to every set eventually disjoint from all the targets. -/
theorem capture (hb : OmegaBounding B) (hp : p ≠ ⊥) (hc : A.Countable) (ne : A.Nonempty)
    (miss : ∀ a ∈ A, p ≤ finiteOn v a)
    (X : ℕ → Set ℕ) (hx : ∀ n, p ≤ meetValue v (X n)) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ z ∈ Orthogonal A, q ≤ meetValue v z ∧
      ∀ s : Set ℕ, (∃ k, ∀ n ≥ k, Disjoint s (X n)) → (z ∩ s).Finite := by
  classical
  obtain ⟨a,rfl⟩ := hc.exists_eq_range ne
  let U (n : ℕ) := ⋃ i ≤ n, a i
  have hu (n) : InIdeal (range a) (U n) := by
    refine ⟨a '' Iic n,(finite_Iic n).image a,image_subset_range _ _,?_⟩
    apply finite_empty.subset
    rintro j ⟨h,out⟩
    obtain ⟨i,hi,hj⟩ := mem_iUnion₂.mp h
    exact out (mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ hi,hj⟩)
  let W n := X n \ U n
  have hw (n) : p ≤ meetValue v (W n) := drop (hx n) (finiteOn_ideal (hu n) miss)
  let e (n k : ℕ) : B := ⨆ _ : n ≤ k, (v ⊓ checkSubset B (W n)) k
  obtain ⟨q,l,nz,f,hf⟩ := clip hb hp e (fun n => (hw n).trans (iInf_le _ n))
  let D n := W n ∩ Iic (f n)
  let z := ⋃ n, D n
  have sm (s : Set ℕ) (k) (hs : ∀ n ≥ k, Disjoint s (W n)) : (z ∩ s).Finite := by
    refine ((finite_Iio k).biUnion fun i _ => (finite_Iic (f i)).subset
      (show D i ⊆ Iic (f i) from inter_subset_right)).subset ?_
    rintro m ⟨h,hm⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion₂.mpr ⟨i,lt_of_not_ge fun h => disjoint_left.mp (hs i h) hm hi.1,hi⟩
  refine ⟨q,l,nz,z,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact sm _ i fun n hn => disjoint_left.mpr fun _ h h' =>
      h'.2 (mem_iUnion₂.mpr ⟨i,hn,h⟩)
  · refine le_iInf fun n => (hf n).trans (iSup_le fun k => iSup_le fun hk => ?_)
    refine iSup_le fun hn => le_iSup_of_le k (le_iSup_of_le hn ?_)
    by_cases h : k ∈ W n
    · have hz : k ∈ z := mem_iUnion.mpr ⟨n,h,hk⟩
      simp [checkSubset,h,hz]
    simp [checkSubset,h]
  · rintro s ⟨k,hk⟩
    exact sm s k fun n hn => (hk n hn).mono_right diff_subset

end InfinitaryCombinatorics.Forcing.MadBounding
