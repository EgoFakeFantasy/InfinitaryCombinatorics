import InfinitaryCombinatorics.MAD.Franklin
import InfinitaryCombinatorics.MAD.Simon

/-!
# Simon's example: a compact Fréchet space whose square is not Fréchet

P. Simon (1980), pp. 750–753. See Hrušák, *Almost disjoint families
and topology*, Proposition 15. Use the topological sum of the two
Franklin compacta; its square contains their product. The witness in
the product is the diagonal of natural points, not the whole product
of the two dense countable sets.
-/
namespace InfinitaryCombinatorics.TBE.PsiSpace.Franklin
open Set MADTheory Filter Topology
open scoped OnePoint
variable {A B : Set (Set ℕ)}

/-- No injectivity of u is needed for the implication. -/
theorem range_orthogonal (ha : ADFamily A) {u : ℕ → ℕ}
    (h : Tendsto (fun n => (N (u n) : OnePoint (PsiSpace A))) atTop (𝓝 ∞)) :
    (range u).Infinite ∧ range u ∈ Orthogonal A := by
  letI := t2Space (𝒜 := A) (fun _ ha' _ hb e => ha.2 _ ha' _ hb e)
  have hc : (∞ : OnePoint (PsiSpace A)) ∈ seqClosure (N '' range u) :=
    ⟨_,fun i => mem_image_of_mem N (mem_range_self i),h⟩
  obtain ⟨t,ht,hi,_⟩ := (infty_mem_seqClosure_nat_iff ha).mp hc
  refine ⟨hi.mono ht,fun a ha' => ?_⟩
  let K := basic (⟨a,ha'⟩ : A) ∅
  have hk : IsCompact K := isCompact_basic _ _
  obtain ⟨i,hi⟩ := eventually_atTop.mp (OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mp h
    K ⟨hk.isClosed,hk⟩)
  apply ((finite_Iio i).image u).subset
  rintro _ ⟨⟨j,rfl⟩,hj⟩
  refine ⟨j,mem_Iio.mpr (lt_of_not_ge (fun hij => ?_)),rfl⟩
  have hmem : nat (u j) ∈ K := inl_mem_basic_iff.mpr ⟨hj,by simp⟩
  rcases hi j hij with ⟨x,hx,hx'⟩ | he
  · exact hx (OnePoint.coe_injective hx' ▸ hmem)
  · exact OnePoint.coe_ne_infty _ he

def diagonal (A B : Set (Set ℕ)) :
    Set (OnePoint (PsiSpace A) × OnePoint (PsiSpace B)) := range fun n => (N n,N n)

/-- The union need only be AD with proper ideal for the closure assertion. -/
theorem mem_closure_diagonal (ha : R0.AlmostDisjoint (A ∪ B)) :
    (∞,∞) ∈ closure (diagonal A B) := by
  apply mem_closure_iff.mpr
  intro W ho hx
  obtain ⟨U,V,hu,hx,hv,hy,sub⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds hx)
  have sa := compact_trace ((OnePoint.isOpen_iff_of_mem hx).mp hu).2
  have sb := compact_trace ((OnePoint.isOpen_iff_of_mem hy).mp hv).2
  by_contra hn
  apply ideal_proper_of_infinite_ad ha
  refine ((ideal_grow (subset_union_left (t := B)) sa).union
    (ideal_grow subset_union_right sb)).mono ?_
  intro n _
  by_cases e : N n ∈ U
  · exact Or.inr (fun h => hn ⟨(N n,N n),sub ⟨e,h⟩,n,rfl⟩)
  · exact Or.inl e

theorem not_mem_seqClosure_diagonal (hm : MAD (A ∪ B)) :
    (∞,∞) ∉ seqClosure (diagonal A B) := by
  rintro ⟨f,hf,ht⟩
  choose u hu using hf
  have he : (fun n => ((N (u n) : OnePoint (PsiSpace A)),
      (N (u n) : OnePoint (PsiSpace B)))) = f := funext hu
  rw [← he] at ht
  obtain ⟨hi,ha⟩ := range_orthogonal (u := u) (ADFamily.mono hm.1.2 subset_union_left)
    (continuous_fst.continuousAt.tendsto.comp ht)
  have hb := (range_orthogonal (u := u) (ADFamily.mono hm.1.2 subset_union_right)
    (continuous_snd.continuousAt.tendsto.comp ht)).2
  obtain ⟨a,ha',hia⟩ := hm.2 (range u) hi
  exact hia (ha'.elim (ha a) (hb a))

theorem product_not_frechet (hm : MAD (A ∪ B)) :
    ¬ FrechetUrysohnSpace (OnePoint (PsiSpace A) × OnePoint (PsiSpace B)) := by
  intro hs
  apply not_mem_seqClosure_diagonal hm
  rw [seqClosure_eq_closure]
  exact mem_closure_diagonal hm.1

private theorem local_lift {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [FrechetUrysohnSpace X] {f : X → Y} (hf : IsOpenEmbedding f)
    {U : Set Y} {x : X} (h : f x ∈ closure U) : f x ∈ seqClosure U := by
  have hx : x ∈ closure (f ⁻¹' U) :=
    hf.isOpenMap.preimage_closure_subset_closure_preimage h
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hx
  exact ⟨f ∘ u,hu,hf.continuous.continuousAt.tendsto.comp ht⟩

/-- The two spaces in the sum are not assumed homeomorphic. -/
theorem sum_square {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [FrechetUrysohnSpace X] [FrechetUrysohnSpace Y]
    (h : ¬ FrechetUrysohnSpace (X × Y)) :
    FrechetUrysohnSpace (X ⊕ Y) ∧ ¬ FrechetUrysohnSpace ((X ⊕ Y) × (X ⊕ Y)) := by
  constructor
  · constructor
    rintro U (x|y) hx
    · exact local_lift IsOpenEmbedding.inl hx
    · exact local_lift IsOpenEmbedding.inr hx
  · intro hs
    have hl : IsInducing (Sum.inl : X → X ⊕ Y) := IsOpenEmbedding.inl.isInducing
    have hr : IsInducing (Sum.inr : Y → X ⊕ Y) := IsOpenEmbedding.inr.isInducing
    exact h (hl.prodMap hr).frechetUrysohnSpace

/-- A compact Hausdorff Fréchet–Urysohn space whose square fails
to be Fréchet–Urysohn, with the topology fixed before all tests. -/
theorem exists_compact_frechet_square :
    ∃ X : Type, ∃ _ : TopologicalSpace X, CompactSpace X ∧ T2Space X ∧
      FrechetUrysohnSpace X ∧ ¬ FrechetUrysohnSpace (X × X) := by
  obtain ⟨A,B,_,hm,hA,hB⟩ := Simon.exists_partitioned_mad
  letI := t2Space (𝒜 := A) (fun _ ha _ hb h => hA.1.2 _ ha _ hb h)
  letI := t2Space (𝒜 := B) (fun _ ha _ hb h => hB.1.2 _ ha _ hb h)
  letI := (frechet_iff_nowhereMAD hA.1).mpr hA
  letI := (frechet_iff_nowhereMAD hB.1).mpr hB
  exact ⟨OnePoint (PsiSpace A) ⊕ OnePoint (PsiSpace B),inferInstance,
    inferInstance,inferInstance,sum_square (product_not_frechet hm)⟩

end InfinitaryCombinatorics.TBE.PsiSpace.Franklin
