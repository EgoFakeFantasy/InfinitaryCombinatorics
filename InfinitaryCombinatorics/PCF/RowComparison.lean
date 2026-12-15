import InfinitaryCombinatorics.PCF.RowCut

/-!
# Comparing two row hulls at a long limit

Shelah, Sh:430, Claim 1.1. The closure on the left uses a given seed;
on the right we may use an initial segment instead of that seed. Only
the small prefix hulls have to satisfy the comparison test, and the
exceptional label may depend on both the prefix and the initial segment.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X Y : Type u} [LinearOrder X] {D : Set X} {δ : X}
  {h : Y → Y → Y} {f : X → Y → Y} {S : Set Y}

/-- Individual members of a limit hull are already read on a proper
prefix of the row set, with the seed unchanged. -/
theorem rowHull_prefix (hd : D ⊆ Iio δ) (hl : δ ∈ StrictLimitPoints D)
    {x : Y} (hx : x ∈ rowHull h f D S) :
    ∃ t : Iio δ, x ∈ rowHull h f (D ∩ Iio t.val) S := by
  obtain ⟨a,ha⟩ := hl.1
  letI : Nonempty (Iio δ) := ⟨⟨a,ha⟩⟩
  let A (t : Iio δ) := D ∩ Iio t.val
  have hm : Monotone A :=
    fun _ _ ht _ hi => ⟨hi.1,lt_of_lt_of_le hi.2 ht⟩
  have he : D ⊆ ⋃ t, A t := by
    intro r hr
    obtain ⟨s,_,hrs,hs⟩ := hl.2 r (hd hr)
    exact mem_iUnion.mpr ⟨⟨s,hs⟩,hr,hrs⟩
  have hy := rowHull_mono he (Subset.rfl : S ⊆ S) hx
  rw [rowHull_iUnion_rows hm] at hy
  exact mem_iUnion.mp hy

variable {μ θ : Cardinal.{u}} {c : Point μ.ord.cof → Cardinal.{u}}

/-- A local test at the common regular anchors of the prefix hulls.
The supplied point only has to lie in the two *full* hulls. -/
def PrefixComparison (h : Point μ → Point μ → Point μ) (f : X → Point μ → Point μ)
    (D : Set X) (δ : X) (S C : Set (Point μ)) (θ : Cardinal.{u}) (c : Point μ.ord.cof → Cardinal.{u}) : Prop :=
  ∀ t : Iio δ, ∀ j, ∃ ξ < μ,
    ∀ w ∈ rowHull h f (D ∩ Iio t.val) (C ∪ S) ∩
      rowHull h f (D ∩ Iio t.val) (rowSeed C (c j)),
      cofAnchor w = w → Order.succ θ < #(Iio w) → ξ < #(Iio w) →
      ∀ x ∈ rowHull h f (D ∩ Iio t.val) (C ∪ S), x < w →
        ∃ z ∈ rowHull h f D (C ∪ S) ∩ rowHull h f D (rowSeed C (c j)), x ≤ z ∧ z < w

/-- A single cutoff works for the entire source hull. In particular
it is chosen from a list of length cf μ fixed independently of S. -/
theorem PrefixComparison.subset {H : Point μ → Point μ → Point μ}
    {F : X → Point μ → Point μ} {C U : Set (Point μ)}
    (hp : PrefixComparison H F D δ U C θ c)
    (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof) (hg : Monotone c)
    (hc : Factors c μ) (hb : ∀ j, θ < c j)
    (hh : CofinalTable H) (hC : IsCofinal C)
    (hd : D ⊆ Iio δ) (hl : δ ∈ StrictLimitPoints D)
    (hδ : μ.ord.cof < Order.cof (Iio δ)) :
    ∃ i, rowHull H F D (C ∪ U) ⊆ rowHull H F D (rowSeed C (rowCut c i)) := by
  classical
  unfold PrefixComparison at hp
  choose b hb' hw using hp
  obtain ⟨i,hi,hrec⟩ := common_rowCut hm hu hc hδ hb'
  obtain ⟨j₀⟩ := hi
  have hd₀ : Order.succ θ ≤ rowCut c i :=
    (Order.succ_le_iff.mpr (hb j₀.val)).trans (le_rowCut c j₀.property)
  refine ⟨i,hh.subset (δ := rowCut c i)
    (fun _ hy _ hz => rowHull_pair hy hz) (fun _ hy _ hz => rowHull_pair hy hz)
    (fun _ hx => subset_rowHull _ _ _ _ (Or.inr hx)) ?_ ?_⟩
  · intro x
    obtain ⟨y,hy,hxy⟩ := hC x
    exact ⟨y,⟨subset_rowHull _ _ _ _ (Or.inl hy),
      subset_rowHull _ _ _ _ (Or.inl hy)⟩,hxy⟩
  rintro w ⟨hwM,hwN⟩ ha hbig x hx hxw
  obtain ⟨t₁,h₁⟩ := rowHull_prefix hd hl hwM
  obtain ⟨t₂,h₂⟩ := rowHull_prefix hd hl hx
  obtain ⟨j,hj,hj'⟩ := rowHull_rowCut hg ⟨j₀⟩ hwN
  obtain ⟨t₃,h₃⟩ := rowHull_prefix hd hl hj'
  obtain ⟨t,hle,ht⟩ := hrec (max (max t₁ t₂) t₃)
  have ma (s : Iio δ) (hst : s ≤ t) : D ∩ Iio s.val ⊆ D ∩ Iio t.val :=
    fun _ hz => ⟨hz.1,lt_of_lt_of_le hz.2 hst⟩
  obtain ⟨h₁₂,ht₃⟩ := max_le_iff.mp hle
  obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp h₁₂
  obtain ⟨z,⟨hz,hz'⟩,hzx,hzw⟩ := hw t j w
    ⟨rowHull_mono (ma _ ht₁) Subset.rfl h₁,rowHull_mono (ma _ ht₃) Subset.rfl h₃⟩
    ha (hd₀.trans_lt hbig) ((ht j hj).trans hbig)
    x (rowHull_mono (ma _ ht₂) Subset.rfl h₂) hxw
  exact ⟨z,⟨hz,rowHull_mono Subset.rfl (rowSeed_mono C (le_rowCut c hj)) hz'⟩,hzx,hzw⟩

end InfinitaryCombinatorics.PCF
