import InfinitaryCombinatorics.MAD.EDAnalytic
import Mathlib.Topology.MetricSpace.Perfect

/-!
# Descriptive obstruction inside a strongly MAD family

Raghavan, *Maximal almost disjoint families of functions*, Corollary 38.
We work directly on the Polish source of an analytic parametrization.
This strengthens the conclusion to countability of *every* analytic
subfamily, without postulating a perfect set theorem for analytic sets.
-/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants MeasureTheory TopologicalSpace

variable {F K : Set (ℕ → ℕ)}

/-- From any relation whose sections are all nonempty and which meets
infinitely many old graphs infinitely often, extract a total selector
escaping the ideal. This uses no maximality assumption. -/
theorem selector_of_active (ad : F.Pairwise ED) {X : Set (ℕ × ℕ)}
    (total : ∀ n, ∃ m, (n,m) ∈ X)
    (act : {g ∈ F | (X ∩ graph g).Infinite}.Infinite) :
    ∃ f, AvoidsGraphs F (graph f) ∧ graph f ⊆ X := by
  classical
  choose w hw using total
  obtain ⟨g,pos,k,hk,sub⟩ := avoid_total_of_active ad act
  let f (n) := if (n,g n) ∈ X then g n else w n
  refine ⟨f,fun bad => pos ?_,?_⟩
  · apply (bad.union (inIdeal_of_mem (mem_image_of_mem graph hk))).mono
    rintro ⟨n,m⟩ (hm : m = g n)
    subst m
    rcases sub (show (n,g n) ∈ graph g from rfl) with hx|hx
    · exact Or.inl (show g n = f n by simp [f,hx])
    exact Or.inr hx
  rintro ⟨n,m⟩ (hm : m = f n)
  subst m
  unfold f
  split
  · assumption
  exact hw n

/-- For countably many infinite groups of old functions, one member of
the original family has arbitrarily late agreements with every group.
The agreeing function in the group may depend on the coordinate. -/
theorem StronglyMADED.group_hits (h : StronglyMADED F)
    (S : ℕ → Set (ℕ → ℕ)) (sub : ∀ i, S i ⊆ F) (inf : ∀ i, (S i).Infinite) :
    ∃ g ∈ F, ∀ i, {n | ∃ f ∈ S i, g n = f n}.Infinite := by
  let X (i) := ⋃ f ∈ S i, graph f
  have total (i n) : ∃ m, (n,m) ∈ X i := by
    obtain ⟨f,hf⟩ := (inf i).nonempty
    exact ⟨f n,mem_iUnion₂.mpr ⟨f,hf,rfl⟩⟩
  have active (i) : {g ∈ F | (X i ∩ graph g).Infinite}.Infinite := by
    refine (inf i).mono fun g hg => ⟨sub i hg,?_⟩
    have big : (graph g).Infinite := (graph_ad h.1.1).1 _ (mem_image_of_mem _ (sub i hg))
    exact big.mono fun _ hm => ⟨mem_iUnion₂.mpr ⟨g,hg,hm⟩,hm⟩
  choose u hu su using fun i => selector_of_active h.1.1 (total i) (active i)
  obtain ⟨g,hg,hit⟩ := h.2 u hu
  refine ⟨g,hg,fun i => (hit i).mono fun n hn => ?_⟩
  obtain ⟨f,hf,he⟩ := mem_iUnion₂.mp (su i (show (n,u i n) ∈ graph (u i) from rfl))
  exact ⟨f,hf,hn.symm.trans he⟩

namespace StronglyMADED

variable {X : Type*} [TopologicalSpace X]

/-- On a nonempty Polish parameter space, a continuous map into the
family must have finite image on some nonempty open set. -/
theorem local_finite_image [PolishSpace X] [Nonempty X] (h : StronglyMADED F)
    (f : X → ℕ → ℕ) (hf : Continuous f) (sub : range f ⊆ F) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ (f '' U).Finite := by
  classical
  by_contra bad
  obtain ⟨B,hB,hn,b⟩ := TopologicalSpace.exists_countable_basis X
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨W,hw,_,_⟩ := b.exists_subset_of_mem_open (mem_univ x) isOpen_univ
  obtain ⟨u,eu⟩ := hB.exists_eq_range ⟨W,hw⟩
  have inf (i : ℕ) : (f '' u i).Infinite := by
    have mem : u i ∈ B := by rw [eu]; exact mem_range_self i
    have ne : (u i).Nonempty := nonempty_iff_ne_empty.mpr (fun e => hn (e ▸ mem))
    exact fun fin => bad ⟨u i,b.isOpen mem,ne,fin⟩
  obtain ⟨g,hg,hit⟩ := h.group_hits (fun i => f '' u i)
    (fun _ => (image_subset_range _ _).trans sub) inf
  let O (N : ℕ) := ⋃ n : {n : ℕ // N ≤ n}, {y : X | f y n.val = g n.val}
  have op (N) : IsOpen (O N) := isOpen_iUnion fun n =>
    (isOpen_discrete ({g n.val} : Set ℕ)).preimage ((continuous_apply n.val).comp hf)
  have dense (N) : Dense (O N) := by
    apply dense_iff_inter_open.mpr
    rintro U ho ⟨z,hz⟩
    obtain ⟨V,hv,_,incl⟩ := b.exists_subset_of_mem_open hz ho
    rw [eu] at hv
    obtain ⟨i,rfl⟩ := hv
    obtain ⟨n,⟨_,⟨y,hy,rfl⟩,eq⟩,lt⟩ := infinite_tail_point (hit i) N
    exact ⟨y,incl hy,mem_iUnion.mpr ⟨⟨n,lt⟩,eq.symm⟩⟩
  have same : (⋂ n, O n) ⊆ {y | f y = g} := by
    intro y hy
    by_contra ne
    have fin : {n | f y n = g n}.Finite :=
      h.1.1 (sub (mem_range_self y)) hg (show f y ≠ g from ne)
    obtain ⟨k,hk⟩ := fin.bddAbove
    obtain ⟨n,hny⟩ := mem_iUnion.mp (mem_iInter.mp hy (k+1))
    exact Nat.not_succ_le_self k (n.property.trans (hk hny))
  have full := closure_minimal same (isClosed_eq hf continuous_const)
  rw [(dense_iInter_of_isOpen_nat op dense).closure_eq] at full
  apply inf 0
  apply (finite_singleton g).subset
  rintro _ ⟨y,_,rfl⟩
  exact full (mem_univ y)

/-- Remove the union of the open pieces with countable image before
using the local theorem. This step handles arbitrary noninjective maps. -/
theorem countable_range [PolishSpace X] (h : StronglyMADED F)
    (f : X → ℕ → ℕ) (hf : Continuous f) (sub : range f ⊆ F) :
    (range f).Countable := by
  classical
  let good := {U : Set X | IsOpen U ∧ (f '' U).Countable}
  let G := ⋃ U : good, U.val
  have ho : IsOpen G := isOpen_iUnion fun U => U.property.1
  obtain ⟨D,hD,cover⟩ := eq_open_union_countable (fun U : good => U.val)
    fun U => U.property.1
  have small : (f '' G).Countable := by
    apply (hD.biUnion (fun U _ => U.property.2)).mono
    rintro _ ⟨x,hx,rfl⟩
    rw [show G = ⋃ U ∈ D, U.val from cover.symm] at hx
    obtain ⟨U,hU,mem⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨U,hU,x,mem,rfl⟩
  apply small.mono
  rintro _ ⟨x,rfl⟩
  by_cases hx : x ∈ G
  · exact mem_image_of_mem f hx
  exfalso
  haveI : Nonempty (↥(Gᶜ)) := ⟨⟨x,hx⟩⟩
  haveI : PolishSpace (↥(Gᶜ)) := ho.isClosed_compl.polishSpace
  let g : ↥(Gᶜ) → ℕ → ℕ := fun z => f z.val
  have sg : range g ⊆ F := by
    rintro _ ⟨z,rfl⟩
    exact sub (mem_range_self z.val)
  obtain ⟨V,hV,ne,fin⟩ := h.local_finite_image g (hf.comp continuous_subtype_val) sg
  obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨y,hy⟩ := ne
  have mem : W ∈ good := by
    refine ⟨hw,(small.union fin.countable).mono ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    by_cases h : z ∈ G
    · exact Or.inl (mem_image_of_mem f h)
    exact Or.inr ⟨⟨z,h⟩,hz,rfl⟩
  exact y.property (mem_iUnion.mpr ⟨⟨W,mem⟩,hy⟩)

theorem analytic_subset_countable (h : StronglyMADED F) (sub : K ⊆ F) (an : AnalyticSet K) :
    K.Countable := by
  obtain ⟨Y,_,_,f,hf,rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp an
  exact h.countable_range f hf sub

theorem borel_subset_countable (h : StronglyMADED F) (sub : K ⊆ F)
    (bor : MeasurableSet K) : K.Countable :=
  h.analytic_subset_countable sub bor.analyticSet

/-- Corollary 38. Mathlib allows the empty set to be perfect. -/
theorem perfect_subset_empty (h : StronglyMADED F) (sub : K ⊆ F) (perf : Perfect K) :
    K = ∅ := by
  have count := h.borel_subset_countable sub perf.closed.measurableSet
  by_contra ne
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable (ℕ → ℕ)
  obtain ⟨f,hf,_,inj⟩ := perf.exists_nat_bool_injection (nonempty_iff_ne_empty.mpr ne)
  have t : #(ℕ → Bool) ≤ ℵ₀ := (mk_range_eq f inj).symm.le.trans
    (le_aleph0_iff_set_countable.mpr (count.mono hf))
  exact aleph0_lt_continuum.not_ge
    (by simpa only [mk_arrow,lift_id,mk_bool,mk_nat,two_power_aleph0] using t)

end StronglyMADED

end InfinitaryCombinatorics.MADTheory
