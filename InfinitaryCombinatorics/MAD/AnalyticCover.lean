import InfinitaryCombinatorics.MAD.HitCore

/-!
# The distributivity lower bound for analytic MAD covers

Castro and Guzmán, *How many analytic sets are needed to form a MAD family?*
(17 April 2025), Theorem 3. Instead of converting a Ramsey null cover using
Plewik's theorem, we produce the required dense open sets directly. We prove
the local version on **each** positive set of the generated ideal.
-/

namespace InfinitaryCombinatorics
open Set Cardinal MeasureTheory Invariants

namespace MADTheory

/-- The pointclass is in Cantor space, not in the discrete topology on sets. -/
def IsAnalyticFamily (A : Set (Set ℕ)) : Prop :=
  AnalyticSet {w : ℕ → Bool | {i | w i = true} ∈ A}

def IsBorelFamily (A : Set (Set ℕ)) : Prop :=
  MeasurableSet {w : ℕ → Bool | {i | w i = true} ∈ A}

namespace Neighbour

variable {e : ℕ → ℕ → ℕ} {x y a : Set ℕ} {A : Set (Set ℕ)}

/-- All but finitely many rows meet each target on only finitely many columns. -/
def Sparse (e : ℕ → ℕ → ℕ) (A : Set (Set ℕ)) : Prop :=
  ∀ a ∈ A, {i | {j | e i j ∈ a}.Infinite}.Finite

/-- No infinite thinning still hits a target. -/
def Avoid (e : ℕ → ℕ → ℕ) (A : Set (Set ℕ)) : Set (Set ℕ) :=
  {x | x.Infinite ∧ ∀ y ⊆ x, y.Infinite → hat e y ∈ Orthogonal A}

theorem avoid_mono (hx : x ∈ Avoid e A) (hy : y.Infinite) (hs : AlmostSubset y x) :
    y ∈ Avoid e A := by
  refine ⟨hy,fun z hz hi a ha => ?_⟩
  have sub : AlmostSubset z (z ∩ x) :=
    (show (y \ x).Finite from hs).subset fun _ h =>
      ⟨hz h.1,fun hm => h.2 ⟨h.1,hm⟩⟩
  exact not_infinite.mp fun h => hit_transfer sub (almostSubset_of_subset inter_subset_left)
    h (hx.2 _ inter_subset_right (sub.infinite hi) a ha)

private theorem avoid_single (h : {i | {j | e i j ∈ a}.Infinite}.Finite)
    (hx : x.Infinite) : ∃ y ⊆ x, y.Infinite ∧ ∀ z ⊆ y, Disjoint (hat e z) a := by
  obtain ⟨y,hy,hf,hd⟩ := edge_decision e (hx.diff h) a
  rcases hd with hd | hd
  · obtain ⟨i,hi⟩ := hf.nonempty
    apply ((hy hi).2 (infinite_of_forall_exists_gt ?_)).elim
    intro k
    obtain ⟨j,hj,hlt⟩ := hf.exists_gt (max i k)
    exact ⟨j,hd i hi j hj ((le_max_left _ _).trans_lt hlt),(le_max_right _ _).trans_lt hlt⟩
  · refine ⟨_,hy.trans diff_subset,hf,fun z hz => disjoint_left.mpr ?_⟩
    rintro _ ⟨i,j,hij,rfl⟩
    exact hd i (hz hij.1) j (hz hij.2.1) hij.2.2.1

theorem output_injective {X : Type*} {f : X → ℕ → Bool} {a b : X}
    (h : output f a = output f b) : f a = f b := by
  funext i
  have he : f a i = true ↔ f b i = true := Set.ext_iff.mp h i
  exact Bool.eq_iff_iff.mpr he

/-- Claim 15 in the dense-open form required by the definition of 𝔥. -/
theorem avoid_dense (ha : ADFamily A) (hc : IsAnalyticFamily A) (hs : Sparse e A) :
    DenseOpen (Avoid e A) := by
  obtain ⟨X,t,p,f,hf,hr⟩ := analyticSet_iff_exists_polishSpace_range.mp hc
  have mem (b : X) : output f b ∈ A := by
    change f b ∈ {w : ℕ → Bool | {i | w i = true} ∈ A}
    rw [← hr]; exact mem_range_self _
  have onto (a) (h : a ∈ A) : ∃ b, output f b = a := by
    classical
    have hm : (fun i => decide (i ∈ a)) ∈ {w : ℕ → Bool | {i | w i = true} ∈ A} :=
      by simpa using h
    rw [← hr] at hm
    obtain ⟨b,hb⟩ := hm
    exact ⟨b,by ext i; simp [output,hb]⟩
  have ad (u v : X) (hne : f u ≠ f v) : (output f u ∩ output f v).Finite :=
    ha.2 _ (mem u) _ (mem v) (fun he => hne (output_injective he))
  refine ⟨fun _ hx => hx.1,fun _ hx _ => avoid_mono hx,fun x hx => ?_⟩
  obtain ⟨y,hy,hi,huni⟩ := uniform_thinning e hf hx
  by_cases hm : y ∈ Hit e f univ
  · obtain ⟨u,_,hu⟩ := hm
    obtain ⟨z,hz,hz',hdis⟩ := avoid_single (hs _ (mem u)) hi
    refine ⟨z,⟨hz',fun w hw hw' a ha' => ?_⟩,hz.trans hy⟩
    obtain ⟨v,rfl⟩ := onto a ha'
    apply not_infinite.mp
    intro h
    have eq := witness_unique hf ad hi huni u v ⟨y,Subset.rfl,hi,hu⟩
      ⟨w,hw.trans hz,hw',h⟩
    have he : output f v = output f u := by simp [output,eq]
    rw [he] at h
    exact h ((hdis w hw).inter_eq ▸ finite_empty)
  · refine ⟨y,⟨hi,fun z hz hz' a ha' => ?_⟩,hy⟩
    obtain ⟨u,rfl⟩ := onto a ha'
    exact not_infinite.mp fun h =>
      hm (huni univ isOpen_univ z hz hz' y Subset.rfl hi ⟨u,trivial,h⟩)

/-- The full completely Ramsey-null conclusion of Claim 15. The original
finite stem can be kept; no hypothesis on the starting infinite set is needed. -/
theorem hit_null (ha : ADFamily A) (hc : IsAnalyticFamily A) (hs : Sparse e A)
    (a : Finset ℕ) (hx : x.Infinite) :
    ∃ y ⊆ x, y.Infinite ∧ (∀ i ∈ a, ∀ j ∈ y, i < j) ∧
      ∀ z ⊆ y, z.Infinite → hat e ((↑a : Set ℕ) ∪ z) ∈ Orthogonal A := by
  obtain ⟨y,hy,hs'⟩ := (avoid_dense ha hc hs).2.2 _ (SetIdeal.infinite_after hx a)
  refine ⟨y,fun _ h => (hs' h).1,hy.1,fun i hi j hj => (hs' hj).2 i hi,?_⟩
  intro z hz hi
  have hall : ((↑a : Set ℕ) ∪ z).Infinite := hi.mono subset_union_right
  have ham : AlmostSubset ((↑a : Set ℕ) ∪ z) y :=
    a.finite_toSet.subset fun _ hn => hn.1.resolve_right (fun h => hn.2 (hz h))
  exact (avoid_mono hy hall ham).2 _ Subset.rfl hall

/-- Pick the rows in the given reservoir. An exceptional row can be the
target itself. No partition normalization or removal of analytic blocks is needed. -/
theorem sparse_rows (ha : ADFamily A) (hi : (traces A x).Infinite) :
    ∃ e : ℕ → ℕ → ℕ, (∀ i j, e i j ∈ x) ∧ (∀ i j, j < e i j) ∧ Sparse e A := by
  let r := hi.natEmbedding _
  choose f hf hg using fun i j => (r i).property.2.exists_gt j
  refine ⟨f,fun i j => (hf i j).1,hg,fun a h => ?_⟩
  have he (i : ℕ) (hm : {j | f i j ∈ a}.Infinite) : (r i).val = a := by
    by_contra hn
    apply (infinite_of_forall_exists_gt (s := (r i).val ∩ a) ?_)
      (ha.2 _ (r i).property.1 _ h hn)
    intro k
    obtain ⟨j,hj,hkj⟩ := hm.exists_gt k
    exact ⟨_,⟨(hf i j).2,hj⟩,hkj.trans (hg i j)⟩
  exact Subsingleton.finite fun i hi' j hj =>
    r.injective (Subtype.ext ((he i hi').trans (he j hj).symm))

end Neighbour

variable {A : Set (Set ℕ)} {B : Set (Set (Set ℕ))}

theorem IsBorelFamily.analytic (h : IsBorelFamily A) : IsAnalyticFamily A := by
  unfold IsBorelFamily at h
  unfold IsAnalyticFamily
  simpa only [image_id] using h.analyticSet_image measurable_id

theorem analytic_cover_escape (ha : ADFamily (⋃₀ B))
    (hc : ∀ D ∈ B, IsAnalyticFamily D) (hb : #B < distributivityNumber)
    {s : Set ℕ} (hs : ¬ InIdeal (⋃₀ B) s) :
    ∃ b ⊆ s, b.Infinite ∧ b ∈ Orthogonal (⋃₀ B) := by
  by_cases ht : (traces (⋃₀ B) s).Finite
  · exact escape_of_small_traces ha hs ((le_aleph0_iff_set_countable.mpr ht.countable).trans_lt
      (aleph0_lt_boundingNumber.trans_le boundingNumber_le_almostDisjointnessNumber))
  obtain ⟨e,he,hg,hsp⟩ := Neighbour.sparse_rows ha ht
  have hd : ∀ D ∈ Neighbour.Avoid e '' B, DenseOpen D := by
    rintro _ ⟨D,hD,rfl⟩
    have hm : D ⊆ ⋃₀ B := subset_sUnion_of_mem hD
    exact Neighbour.avoid_dense (ha.mono hm) (hc _ hD) (fun a h => hsp a (hm h))
  obtain ⟨x,hx,_,hw⟩ := (distributes_iff distributivityNumber).mpr le_rfl _
    (mk_image_le.trans_lt hb) hd _ infinite_univ
  refine ⟨Neighbour.hat e x,?_,Neighbour.hat_infinite hg hx,?_⟩
  · rintro _ ⟨i,j,_,rfl⟩; exact he i j
  · intro a ham
    obtain ⟨D,hD,ha'⟩ := mem_sUnion.mp ham
    exact (hw _ (mem_image_of_mem _ hD)).2 x Subset.rfl hx _ ha'

theorem nowhereMAD_of_analytic_cover (ha : ADFamily (⋃₀ B))
    (hc : ∀ D ∈ B, IsAnalyticFamily D) (hb : #B < distributivityNumber) :
    NowhereMAD (⋃₀ B) :=
  ⟨ha,fun _ hs => analytic_cover_escape ha hc hb hs⟩

/-- Castro–Guzmán Theorem 3, family by family. -/
theorem distributivity_le_analytic_cover (hm : MAD (⋃₀ B)) (hc : ∀ D ∈ B, IsAnalyticFamily D) :
    distributivityNumber ≤ #B :=
  le_of_not_gt fun h =>
    nowhereMAD_not_MAD hm.1 (nowhereMAD_of_analytic_cover hm.1.2 hc h) hm

theorem distributivity_le_analytic_index {ι : Type} {F : ι → Set (Set ℕ)}
    (hm : MAD (⋃ i, F i)) (hc : ∀ i, IsAnalyticFamily (F i)) :
    distributivityNumber ≤ #ι := by
  have hm' : MAD (⋃₀ range F) := by simpa only [sUnion_range] using hm
  exact (distributivity_le_analytic_cover hm' (forall_mem_range.mpr hc)).trans mk_range_le

def CoverWitness (Γ : Set (Set ℕ) → Prop) (B : Set (Set (Set ℕ))) : Prop :=
  MAD (⋃₀ B) ∧ ∀ D ∈ B, Γ D

noncomputable def analyticMADNumber : Cardinal := minimumSize (CoverWitness IsAnalyticFamily)
noncomputable def borelMADNumber : Cardinal := minimumSize (CoverWitness IsBorelFamily)

private theorem borel_singleton (x : Set ℕ) : IsBorelFamily {x} := by
  classical
  have eq : {w : ℕ → Bool | {i | w i = true} ∈ ({x} : Set (Set ℕ))} =
      {fun i => decide (i ∈ x)} := by
    ext w
    simp only [mem_setOf_eq,mem_singleton_iff]
    constructor
    · intro he
      funext i
      apply Bool.eq_iff_iff.mpr
      simpa using Set.ext_iff.mp he i
    · rintro rfl; ext i; simp
  unfold IsBorelFamily
  rw [eq]
  exact measurableSet_singleton _

theorem exists_borel_cover :
    ∃ B, CoverWitness IsBorelFamily B ∧ #B ≤ almostDisjointnessNumber := by
  obtain ⟨A,hA,he⟩ := exists_minimum_mad_nat
  let g (a : Set ℕ) : Set (Set ℕ) := {a}
  have hg : ⋃₀ (g '' A) = A := by ext x; simp [g]
  exact ⟨g '' A,⟨hg.symm ▸ hA,forall_mem_image.mpr fun a _ => borel_singleton a⟩,
    mk_image_le.trans he.le⟩

theorem min_borel_cover : ∃ B, CoverWitness IsBorelFamily B ∧ #B = borelMADNumber := by
  obtain ⟨B,hB,_⟩ := exists_borel_cover
  exact minimumSize_attained ⟨B,hB⟩

theorem min_analytic_cover : ∃ B, CoverWitness IsAnalyticFamily B ∧ #B = analyticMADNumber := by
  obtain ⟨B,hB,_⟩ := exists_borel_cover
  exact minimumSize_attained ⟨B,hB.1,fun D hd => (hB.2 D hd).analytic⟩

/-- Attained minima. Uncountability follows from the proof, rather than
being imposed on the definition of an admissible cover. -/
theorem analytic_cover_bounds :
    ℵ₁ ≤ distributivityNumber ∧ distributivityNumber ≤ analyticMADNumber ∧
      analyticMADNumber ≤ borelMADNumber ∧ borelMADNumber ≤ almostDisjointnessNumber := by
  obtain ⟨B,hB,he⟩ := min_analytic_cover
  obtain ⟨D,hD,hd⟩ := min_borel_cover
  obtain ⟨C,hC,hc⟩ := exists_borel_cover
  refine ⟨pseudo_bounds.1.trans (tower_bounds.1.trans tower_bounds.2),?_,?_,
    (minimumSize_le hC).trans hc⟩
  · exact (distributivity_le_analytic_cover hB.1 hB.2).trans he.le
  · have hw : CoverWitness IsAnalyticFamily D := ⟨hD.1,fun E h => (hD.2 E h).analytic⟩
    exact (minimumSize_le hw).trans hd.le

end MADTheory
end InfinitaryCombinatorics
