import InfinitaryCombinatorics.Principles.IdealRowSplitting
import InfinitaryCombinatorics.Foundations.Representatives

/-!
# One labelling for many positive sets and all sufficiently late columns

The ideals, positive domains and rows can all vary. A single function
on the regular cardinal labels each of the requested sets of cofinal
values in every possible way. Only the point at which columns start to
work depends on the request.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal PCF
universe u

variable {τ : Cardinal.{u}} {ι K : Type u}

/-- Label every cofinal set on a list simultaneously. The label at a
point is at most the point itself, including off the chosen values. -/
theorem cofinal_labelling (ht : τ.IsRegular) (small : #ι ≤ τ)
    (A : ι → Set (Point τ)) (cof : ∀ i, IsCofinal (A i)) :
    ∃ label : Point τ → Point τ, (∀ b, label b ≤ b) ∧
      ∀ i a, ∃ b ∈ A i, label b = a := by
  classical
  let D (r : ι × Point τ) := A r.1 ∩ Ici r.2
  have num : #(ι × Point τ) ≤ τ := by
    simp only [mk_prod,Cardinal.lift_id,mk_ord_toType]
    exact mul_le_of_le ht.aleph0_le small le_rfl
  have enough (r) : #(ι × Point τ) ≤ #(D r) := by
    have co : IsCofinal (D r) := by
      intro a
      obtain ⟨b,hb,le⟩ := cof r.1 (max a r.2)
      exact ⟨b,⟨hb,(le_max_right _ _).trans le⟩,(le_max_left _ _).trans le⟩
    have eq : Order.cof (Point τ) = τ := (Ordinal.cof_toType _).trans ht.cof_ord
    exact num.trans (eq.ge.trans (Order.cof_le co))
  obtain ⟨e,inj,mem⟩ := distinct_representatives D enough
  let label := Function.extend e Prod.snd id
  have at_e (r) : label (e r) = r.2 := inj.extend_apply _ _ _
  refine ⟨label,?_,fun i a => ⟨e (i,a),(mem (i,a)).1,at_e _⟩⟩
  intro b
  by_cases hb : b ∈ range e
  · obtain ⟨r,rfl⟩ := hb
    rw [at_e]
    exact (mem r).2
  exact le_of_eq (Function.extend_apply' _ _ _ hb)

variable [LinearOrder K]

/-- Once a column has cofinally many positive fibres, every later
column does as well. Press down only on the earlier positive fibre. -/
theorem Normal.tail_fibers {J : SetIdeal (Point τ)} (hn : Normal J)
    (bounded : ∀ a, J.Small (· ∈ Iic a)) (ht : τ.IsRegular)
    {S : Set (Point τ)} (hs : Positive J S) (short : #K < τ)
    {f : Point τ → K → Point τ}
    (rows : ∀ δ ∈ S, Monotone (f δ) ∧ (∀ k, f δ k < δ) ∧
      ∀ a < δ, ∃ k, a ≤ f δ k) :
    ∃ k₀, ∀ k ≥ k₀, IsCofinal {b | Positive J {δ ∈ S | f δ k = b}} := by
  have co : Order.cof (Point τ) = τ := (Ordinal.cof_toType _).trans ht.cof_ord
  obtain ⟨k₀,hk₀⟩ := hn.cofinal_positive_fibers bounded hs (short.trans_eq co.symm) f
    (fun δ hd a ha => by
      obtain ⟨k,hk⟩ := (rows δ hd).2.2 a ha
      exact ⟨k,hk,(rows δ hd).2.1 k⟩)
  refine ⟨k₀,?_⟩
  intro k hk a
  obtain ⟨b,hb,le⟩ := hk₀ a
  obtain ⟨c,hc⟩ := pressing_down J hn hb (f := fun δ => f δ k)
    (fun δ hd => (rows δ hd.1).2.1 k)
  obtain ⟨δ,⟨⟨hd,eq⟩,eq'⟩,_⟩ := (positive_iff_meets J _).mp hc univ Filter.univ_mem
  refine ⟨c,fun small => hc (J.subset_small small fun _ m => ⟨m.1.1,m.2⟩),?_⟩
  exact (le.trans_eq eq.symm).trans (((rows δ hd).1 hk).trans_eq eq')

/-- Even for different ideals, the same label works at all later columns.
The family of tests can have the full size of the ambient cardinal. -/
theorem simultaneous_splitting (ht : τ.IsRegular) (many : #ι ≤ τ) (short : #K < τ)
    (J : ι → SetIdeal (Point τ)) (normal : ∀ i, Normal (J i))
    (bounded : ∀ i a, (J i).Small (· ∈ Iic a)) (S : ι → Set (Point τ))
    (pos : ∀ i, Positive (J i) (S i)) (f : ι → Point τ → K → Point τ)
    (rows : ∀ i, ∀ δ ∈ S i, Monotone (f i δ) ∧ (∀ k, f i δ k < δ) ∧
      ∀ a < δ, ∃ k, a ≤ f i δ k) :
    ∃ label : Point τ → Point τ, (∀ b, label b ≤ b) ∧
      ∀ i, ∃ k₀, ∀ k ≥ k₀,
        PositivePartition (J i) (S i) (fun a => {δ ∈ S i | label (f i δ k) = a}) := by
  classical
  choose first good using fun i => (normal i).tail_fibers (bounded i) ht (pos i) short (rows i)
  let B (i : ι) (k : K) := {b | Positive (J i) {δ ∈ S i | f i δ k = b}}
  let A (p : ι × K) := if first p.1 ≤ p.2 then B p.1 p.2 else univ
  have size : #(ι × K) ≤ τ := by
    simp only [mk_prod,Cardinal.lift_id]
    exact mul_le_of_le ht.aleph0_le many short.le
  have co (p) : IsCofinal (A p) := by
    unfold A
    split
    · exact good _ _ ‹_›
    · exact fun a => ⟨a,mem_univ _,le_rfl⟩
  obtain ⟨label,low,hit⟩ := cofinal_labelling ht size A co
  refine ⟨label,low,fun i => ⟨first i,?_⟩⟩
  intro k hk
  refine ⟨?_,?_,?_⟩
  · intro a
    obtain ⟨b,hb,eq⟩ := hit (i,k) a
    have pos' : b ∈ B i k := (show A (i,k) = B i k from ite_eq_left hk) ▸ hb
    exact fun small => pos' ((J i).subset_small small fun _ m =>
      ⟨m.1,(congrArg label m.2).trans eq⟩)
  · intro a b h
    exact disjoint_left.mpr fun _ ha hb => h (ha.2.symm.trans hb.2)
  ext δ
  rw [mem_iUnion]
  exact ⟨fun ⟨_,h⟩ => h.1,fun h => ⟨_,h,rfl⟩⟩

end InfinitaryCombinatorics.SetIdeal
