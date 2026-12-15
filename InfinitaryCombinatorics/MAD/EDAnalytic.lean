import InfinitaryCombinatorics.MAD.EDLocal
import InfinitaryCombinatorics.MAD.Analytic

/-! Raghavan, *There is a Van Douwen MAD family*, Theorem 3 and
Corollaries 1–3. The source topology is Baire space. The bound applies
to arbitrary positive sets of pairs, not just graphs. It does not say
that ordinary maximal eventually different families are nonanalytic. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Invariants MeasureTheory

/-- Push forward a finite cover with its finite exceptional set. -/
theorem inIdeal_push {X Y : Type*} (e : X → Y) {A : Set (Set X)} {s : Set X}
    (h : InIdeal A s) : InIdeal (Set.image e '' A) (e '' s) := by
  obtain ⟨F,hf,sub,small⟩ := h
  refine ⟨_,hf.image (Set.image e),image_mono sub,(small.image e).subset ?_⟩
  rintro _ ⟨⟨x,hx,rfl⟩,out⟩
  refine ⟨x,⟨hx,fun mem => ?_⟩,rfl⟩
  obtain ⟨a,ha,he⟩ := mem_iUnion₂.mp mem
  exact out (mem_iUnion₂.mpr ⟨e '' a,mem_image_of_mem _ ha,mem_image_of_mem _ he⟩)

theorem nowhereMAD_image_of_equiv {X Y : Type*} (e : X ≃ Y) {A : Set (Set X)}
    (h : NowhereMAD A) : NowhereMAD (Set.image e '' A) := by
  constructor
  · constructor
    · rintro _ ⟨a,ha,rfl⟩
      exact (h.1.1 _ ha).image e.injective.injOn
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ ne
    rw [← image_inter e.injective]
    exact (h.1.2 _ ha _ hb (fun eq => ne (eq ▸ rfl))).image _
  intro s pos
  have hp : ¬ InIdeal A (e ⁻¹' s) := fun sm => pos (by simpa using inIdeal_push e sm)
  obtain ⟨t,sub,hi,orth⟩ := h.2 _ hp
  refine ⟨e '' t,image_subset_iff.mpr sub,hi.image e.injective.injOn,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  rw [← image_inter e.injective]
  exact (orth _ ha).image _

variable {F : Set (ℕ → ℕ)}

/-- The Cantor code of the graph under any enumeration of the plane. -/
def graphCode (e : ℕ × ℕ ≃ ℕ) (f : ℕ → ℕ) (n : ℕ) : Bool :=
  decide ((e.symm n).2 = f (e.symm n).1)

theorem graphCode_continuous (e : ℕ × ℕ ≃ ℕ) : Continuous (graphCode e) := by
  refine continuous_pi fun n => ?_
  exact (continuous_of_discreteTopology
    (f := fun m : ℕ => decide ((e.symm n).2 = m))).comp
      (show Continuous (fun f : ℕ → ℕ => f (e.symm n).1) from continuous_apply _)

theorem graphCode_image (e : ℕ × ℕ ≃ ℕ) :
    graphCode e '' F = adCodes (Set.image e '' (graph '' F)) := by
  have eq (f : ℕ → ℕ) : {n | graphCode e f n = true} = e '' graph f := by
    ext n
    simp only [graphCode,mem_setOf_eq,decide_eq_true_eq]
    constructor
    · exact fun h => ⟨e.symm n,h,e.apply_symm_apply n⟩
    rintro ⟨p,hp,rfl⟩
    simpa only [Equiv.symm_apply_apply] using! hp
  ext z
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,mem_image_of_mem _ hf,(eq f).symm⟩
  rintro ⟨_,⟨f,hf,rfl⟩,he⟩
  refine ⟨f,hf,?_⟩
  funext n
  apply Bool.eq_iff_iff.mpr
  exact Set.ext_iff.mp ((eq f).trans he) n

theorem analytic_graphCodes (e : ℕ × ℕ ≃ ℕ) (ha : AnalyticSet F) :
    AnalyticSet (adCodes (Set.image e '' (graph '' F))) := by
  rw [← graphCode_image]
  exact ha.image_of_continuous (graphCode_continuous _)

/-- Theorem 3, with every avoiding set X quantified in NowhereMAD. -/
theorem analytic_graph_nowhereMAD (h : F.Pairwise ED) (ha : AnalyticSet F) :
    NowhereMAD (graph '' F) := by
  let e := Nat.pairEquiv
  have ad : ADFamily (Set.image e '' (graph '' F)) :=
    ADFamily.mono ((almostDisjoint_equiv e _).mpr (withColumns_ad h)).2
      (image_mono subset_union_left)
  have hm := analytic_nowhereMAD ad (analytic_graphCodes e ha)
  simpa only [family_image_inverse] using nowhereMAD_image_of_equiv e.symm hm

theorem analytic_graph_escape (h : F.Pairwise ED) (ha : AnalyticSet F)
    {X : Set (ℕ × ℕ)} (pos : AvoidsGraphs F X) :
    ∃ Y ⊆ X, Y.Infinite ∧ ∀ g ∈ F, (Y ∩ graph g).Finite := by
  obtain ⟨Y,s,i,m⟩ := (analytic_graph_nowhereMAD h ha).2 _ pos
  exact ⟨Y,s,i,fun _ hg => m _ (mem_image_of_mem _ hg)⟩

theorem analytic_trivial_edTrace (h : F.Pairwise ED) (ha : AnalyticSet F) :
    TrivialEDTrace F :=
  (trivial_trace_iff_graph_nowhereMAD h).mpr (analytic_graph_nowhereMAD h ha)

theorem VanDouwen.not_analytic (h : VanDouwen F) : ¬ AnalyticSet F :=
  fun ha => h.nontrivial_trace (analytic_trivial_edTrace h.1 ha)

theorem StronglyMADED.not_analytic (h : StronglyMADED F) : ¬ AnalyticSet F :=
  h.vanDouwen.not_analytic

theorem VanDouwen.not_borel (h : VanDouwen F) : ¬ MeasurableSet F :=
  fun hm => h.not_analytic hm.analyticSet

theorem exists_nonanalytic_maximalED :
    ∃ F : Set (ℕ → ℕ), MaximalED F ∧ VanDouwen F ∧ ¬ AnalyticSet F := by
  obtain ⟨F,h,_⟩ := exists_vanDouwen
  exact ⟨F,maximalED_of_vanDouwen h,h,h.not_analytic⟩

end InfinitaryCombinatorics.MADTheory
