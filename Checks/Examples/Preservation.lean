import InfinitaryCombinatorics

/-! 树力迫、最终相异族、理想比较与保持。 -/

open Set Cardinal InfinitaryCombinatorics

section MillerMadConsumers
open MADTheory Invariants Forcing

example {A : Set (Set ℕ)} {p : MadMiller.Algebra} {v : ℕ → MadMiller.Algebra}
    (hp : p ≠ ⊥) (h : p ≤ infiniteValue v) (f : ∀ a ∈ A, p ≤ finiteOn v a) :
    ∃ w : ℕ → Completion (Cohen.Poset ℕ), InfiniteName w ∧
      ∀ s, InIdeal A s → finiteOn w s = ⊤ := by
  obtain ⟨w,hw,hf⟩ := MadMiller.destruction_transfer hp h f
  exact ⟨w,hw,fun _ hs => top_unique (finiteOn_ideal hs (fun a ha => (hf a ha).ge))⟩

example {A : Set (Set ℕ)}
    (h : ∀ w : ℕ → Completion (Cohen.Poset ℕ), InfiniteName w →
      (⨅ a : A, finiteOn w a.val) = ⊥) (v : ℕ → MadMiller.Algebra) :
    infiniteValue v ⊓ (⨅ a : A, finiteOn v a.val) = ⊥ :=
  MadMiller.of_cohen h inf_le_left (fun a ha => inf_le_right.trans (iInf_le _ (⟨a,ha⟩ : A)))

example (h : boundingNumber = 𝔠) :
    ∃ A, Tight A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 ∧
      ∀ v : ℕ → MadMiller.Algebra, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥ := by
  obtain ⟨A,ht,hs,hm,hc⟩ := tight_of_b_eq_c h
  exact ⟨A,ht,hs,hm,hc,fun _ hv => MadMiller.preserves_tight ht hv⟩
end MillerMadConsumers

section MillerTraceConsumers
open Invariants Forcing SetIdeal

example {A : Set (Set ℕ)} (ha : MAD A) (small : #A < dominatingNumber) :
    ¬ Katetov (generatedIdeal A) MadMiller.trace :=
  fun h => small.not_ge (MadMiller.dominating_le_of_reduction ha h)

example {A : Set (Set ℕ)} (ha : MAD A) (small : #A < dominatingNumber)
    (v : ℕ → MadMiller.Algebra) :
    infiniteValue v ⊓ (⨅ a : A, finiteOn v a.val) = ⊥ :=
  MadMiller.of_lt_d ha small inf_le_left (fun a ha => inf_le_right.trans (iInf_le _ (⟨a,ha⟩ : A)))

example (h : MADTheory.almostDisjointnessNumber < dominatingNumber) :
    ∃ A : Set (Set ℕ), MAD A ∧ #A = MADTheory.almostDisjointnessNumber ∧
      ∀ v : ℕ → MadMiller.Algebra, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥ := by
  obtain ⟨A,ha,hc⟩ := MADTheory.spectrum_min.1
  exact ⟨A,ha,hc,fun _ hv => MadMiller.preserves_small ha (hc.trans_lt h) hv⟩
end MillerTraceConsumers

section MillerUnboundedConsumers
open Invariants Forcing SetIdeal

example {J : SetIdeal ℕ} (hj : Admissible J) :
    MadMiller.Destroys J (⊤ : MadMiller.Algebra) ↔ Katetov J MadMiller.trace :=
  (MadMiller.miller_local_iff_top hj).symm.trans (MadMiller.miller_iff_trace hj)

example {A : Set (Set ℕ)} (ha : MAD A) (h : MADTheory.Tight A) :
    ¬ Katetov (generatedIdeal A) MadMiller.trace :=
  (MadMiller.mad_iff_trace ha).mp fun _ hw => MadMiller.preserves_tight h hw

example {B : Type} [CompleteBooleanAlgebra B] {p : B} {x : ℕ → ℕ → B}
    {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (hx : PartitionName x)
    (ub : ∀ g, p ≤ (leStar x (checkName B g))ᶜ)
    (red : Katetov (generatedIdeal A) MadMiller.trace) :
    ∃ w : ℕ → B, p ≤ infiniteValue w ∧ p ≤ ⨅ a : A, finiteOn w a.val := by
  have hj : Admissible (generatedIdeal A) :=
    ⟨ideal_proper_of_infinite_ad ha,fun _ => inIdeal_of_finite _ (finite_singleton _)⟩
  obtain ⟨w,inf,small⟩ := MadMiller.from_unbounded hj red hx ub
  exact ⟨w,inf,le_iInf fun a => small _ (inIdeal_of_mem a.property)⟩
end MillerUnboundedConsumers

section MillerDomainConsumers
open Invariants Forcing SetIdeal

example {J : SetIdeal ℕ} (hj : Admissible J)
    {b : MadMiller.Algebra} {v : ℕ → MadMiller.Algebra} (hb : b ≠ ⊥)
    (hi : b ≤ infiniteValue v) (hm : ∀ a : Set ℕ, J.Small (· ∈ a) → b ≤ finiteOn v a) :
    KatetovBlass J MadMiller.trace :=
  (MadMiller.trace_iff_katetovBlass hj).mp (MadMiller.trace_reduction hb hi hm)

example {A : Set (Set ℕ)} (ha : MAD A) (small : #A < dominatingNumber)
    {W : Set (List ℕ)} (hW : Positive MadMiller.trace W) (f : W → ℕ) :
    ∃ a : Set ℕ, (generatedIdeal A).Small (· ∈ a) ∧
      Positive MadMiller.trace (Subtype.val '' (f ⁻¹' a : Set W)) :=
  MadMiller.no_trace_iff_positive.mp
    (fun h => small.not_ge (MadMiller.dominating_le_of_reduction ha h)) W hW f
end MillerDomainConsumers

section MadSacksConsumers
open Forcing MADTheory Invariants

example {A : Set (Set ℕ)} (h : Tight A) (v : ℕ → ℕ → Sacks.Algebra)
    {p : Sacks.Algebra} (hp : p ≠ ⊥) (hv : ∀ j, PositiveBelow A p (v j)) :
    ∃ r : Sacks.Poset, cone r ≤ p ∧ ∃ b, InIdeal A b ∧ ∀ j, cone r ≤ meetValue (v j) b :=
  Sacks.preserves_tight h v hp hv

example {A : Set (Set ℕ)} (h : Tight A) (v : ℕ → ℕ → Sacks.Algebra)
    {p : Sacks.Algebra} (hv : ∀ j, PositiveBelow A p (v j)) :
    p ≤ ⨆ b, ⨆ _ : InIdeal A b, ⨅ j, meetValue (v j) b :=
  Sacks.hits_value (I := generatedIdeal A) h.2 v hv

example {A : Set (Set ℕ)} (h : Tight A) {v : ℕ → Sacks.Algebra}
    {p : Sacks.Algebra} (hv : p ≤ infiniteValue v)
    (ho : ∀ a ∈ A, p ≤ finiteOn v a) : p = ⊥ :=
  Sacks.mad_below h hv ho

example (h : boundingNumber = 𝔠) :
    ∃ A : Set (Set ℕ), CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 ∧
      ∀ v : ℕ → Sacks.Algebra, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥ := by
  obtain ⟨A,ht,hc,hm,he⟩ := tight_of_b_eq_c h
  exact ⟨A,hc,hm,he,fun _ hv => Sacks.preserves_mad ht hv⟩

example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : MADValue Sacks.Algebra ℵ₁ :=
  Sacks.mad ch

end MadSacksConsumers

section SacksTraceConsumers
open Invariants Forcing SetIdeal

example {A : Set (Set ℕ)} (ha : MAD A) (small : #A < 𝔠) :
    ¬ Katetov (generatedIdeal A) Sacks.trace :=
  fun h => small.not_ge (Sacks.continuum_le_of_reduction ha h)

example {A : Set (Set ℕ)} (ha : MAD A) (small : #A < 𝔠)
    (v : ℕ → Sacks.Algebra) :
    infiniteValue v ⊓ (⨅ a : A, finiteOn v a.val) = ⊥ :=
  Sacks.of_lt_continuum ha small inf_le_left (fun a ha => inf_le_right.trans (iInf_le _ (⟨a,ha⟩ : A)))

example (h : MADTheory.almostDisjointnessNumber < 𝔠) :
    ∃ A : Set (Set ℕ), MAD A ∧ #A = MADTheory.almostDisjointnessNumber ∧
      ∀ v : ℕ → Sacks.Algebra, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥ := by
  obtain ⟨A,ha,hc⟩ := MADTheory.spectrum_min.1
  exact ⟨A,ha,hc,fun _ hv => Sacks.preserves_small ha (hc.trans_lt h) hv⟩
end SacksTraceConsumers

section SacksNewRealConsumers
open Invariants Forcing SetIdeal

example {J : SetIdeal ℕ} (hj : Admissible J) :
    Sacks.Destroys J (⊤ : Sacks.Algebra) ↔ Katetov J Sacks.trace :=
  (Sacks.sacks_local_iff_top hj).symm.trans (Sacks.sacks_iff_trace hj)

example {A : Set (Set ℕ)} (ha : MAD A) (h : ∀ w : ℕ → Completion (Cohen.Poset ℕ), InfiniteName w →
      (⨅ a : A, finiteOn w a.val) = ⊥) :
    ¬ Katetov (generatedIdeal A) Sacks.trace :=
  (Sacks.mad_iff_trace ha).mp fun _ hw =>
    Sacks.of_cohen ha h (le_top.trans (infiniteValue_iff.mpr hw).ge)
      (fun a ha => iInf_le _ (⟨a,ha⟩ : A))

example {B : Type} [CompleteBooleanAlgebra B] {p : B} {x : ℕ → Bool → B}
    {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (hx : PartitionName x)
    (ub : Sacks.Fresh x p)
    (red : Katetov (generatedIdeal A) Sacks.trace) :
    ∃ w : ℕ → B, p ≤ infiniteValue w ∧ p ≤ ⨅ a : A, finiteOn w a.val := by
  have hj : Admissible (generatedIdeal A) :=
    ⟨ideal_proper_of_infinite_ad ha,fun _ => inIdeal_of_finite _ (finite_singleton _)⟩
  obtain ⟨w,inf,small⟩ := Sacks.from_new_real hj red hx ub
  exact ⟨w,inf,le_iInf fun a => small _ (inIdeal_of_mem a.property)⟩
end SacksNewRealConsumers

section SacksDomainConsumers
open Invariants Forcing SetIdeal

example {J : SetIdeal ℕ} (hj : Admissible J)
    {b : Sacks.Algebra} {v : ℕ → Sacks.Algebra} (hb : b ≠ ⊥)
    (hi : b ≤ infiniteValue v) (hm : ∀ a : Set ℕ, J.Small (· ∈ a) → b ≤ finiteOn v a) :
    KatetovBlass J Sacks.trace :=
  (Sacks.trace_iff_katetovBlass hj).mp (Sacks.trace_reduction hb hi hm)

example {A : Set (Set ℕ)} (ha : MAD A) (small : #A < 𝔠)
    {W : Set (List Bool)} (hW : Positive Sacks.trace W) (f : W → ℕ) :
    ∃ a : Set ℕ, (generatedIdeal A).Small (· ∈ a) ∧
      Positive Sacks.trace (Subtype.val '' (f ⁻¹' a : Set W)) :=
  (Sacks.no_trace_iff_positive (J := generatedIdeal A)
    ⟨ideal_proper_of_infinite_ad ha.1,fun _ => inIdeal_of_finite _ (finite_singleton _)⟩).mp
    (fun h => small.not_ge (Sacks.continuum_le_of_reduction ha h)) W hW f
end SacksDomainConsumers

section MadEDConsumers
open MADTheory Invariants MeasureTheory

example {F : Set (ℕ → ℕ)} (h : F.Pairwise ED) {f : ℕ → ℕ} :
    MaximalOn (graphSlices F f) (graph f) ↔
      ∀ s : Set ℕ, s.Infinite → ∃ g ∈ F, {n ∈ s | f n = g n}.Infinite :=
  mem_edTrace_iff_agreement h

example {F : Set (ℕ → ℕ)} (h : StronglyMADED F) (s : ℕ → Set ℕ) (u : ℕ → ℕ → ℕ)
    (pos : ∀ i, ¬ InIdeal (graph '' F) (partialGraph (s i) (u i))) :
    ∃ g ∈ F, ∀ i, {n ∈ s i | u i n = g n}.Infinite := h.partial s u pos

example {F : Set (ℕ → ℕ)} (h : MaximalED F) :
    TrivialEDTrace F ↔ SetIdeal.Frechet (generatedIdeal (graph '' F)) :=
  (trivial_trace_iff_graph_nowhereMAD h.1).trans (nowhereMAD_iff_frechet (graph_ad h.1))

example {F : Set (ℕ → ℕ)} (h : F.Pairwise ED) (ha : AnalyticSet F)
    {X : Set (ℕ × ℕ)} (pos : ¬ InIdeal (graph '' F) X) :
    ∃ Y ⊆ X, Y.Infinite ∧ ∀ g ∈ F, (Y ∩ graph g).Finite :=
  analytic_graph_escape h ha pos

example {F : Set (ℕ → ℕ)} (h : StronglyMADED F) :
    MAD (withColumns F) ∧ ¬ AnalyticSet F :=
  ⟨vanDouwen_iff_graph_mad.mp h.vanDouwen,h.not_analytic⟩

example : ∃ F : Set (ℕ → ℕ), MaximalED F ∧ #F = 𝔠 ∧ ¬ MeasurableSet F := by
  obtain ⟨F,h,size⟩ := exists_vanDouwen
  exact ⟨F,maximalED_of_vanDouwen h,size,h.not_borel⟩

end MadEDConsumers

section StrongED
open MADTheory Invariants MeasureTheory

example (b : boundingNumber = 𝔠) {F : Set (ℕ → ℕ)} (ad : F.Pairwise ED) (lt : #F < 𝔠) :
    ∃ D, F ⊆ D ∧ #D = 𝔠 ∧ StronglyMADED D ∧ MAD (withColumns D) ∧ ¬ AnalyticSet D := by
  obtain ⟨D,sub,size,strong⟩ := stronglyMADED_extension b ad lt
  exact ⟨D,sub,size,strong,vanDouwen_iff_graph_mad.mp strong.vanDouwen,strong.not_analytic⟩

example (b : boundingNumber = 𝔠) :
    ∃ D : Set (ℕ → ℕ), #D = 𝔠 ∧ ∀ s : ℕ → Set ℕ, ∀ u : ℕ → ℕ → ℕ,
      (∀ i, AvoidsGraphs D (partialGraph (s i) (u i))) →
      ∃ g ∈ D, ∀ i, {n ∈ s i | u i n = g n}.Infinite := by
  obtain ⟨D,h,size⟩ := stronglyMADED_of_b_eq_c b
  exact ⟨D,size,h.partial⟩
end StrongED

section EDPerfect
open MADTheory MeasureTheory TopologicalSpace

example {F K : Set (ℕ → ℕ)} (sub : K ⊆ F) (an : AnalyticSet K)
    (unc : ℵ₀ < #K) : ¬ StronglyMADED F :=
  fun h => unc.not_ge (le_aleph0_iff_set_countable.mpr (h.analytic_subset_countable sub an))

example {F : Set (ℕ → ℕ)} (h : StronglyMADED F)
    {X : Type} [TopologicalSpace X] [PolishSpace X] (large : ℵ₀ < #X)
    (f : X → ℕ → ℕ) (hf : Continuous f) (sub : range f ⊆ F) :
    ¬ Function.Injective f := by
  intro inj
  have small := le_aleph0_iff_set_countable.mpr (h.countable_range f hf sub)
  rw [mk_range_eq f inj] at small
  exact large.not_ge small
end EDPerfect

section BorelMEDConsumers
open MADTheory Invariants

example {f : ℕ → ℕ} (h : (BorelMED.tips f).Finite) :
    ∃ g, {n ∈ BorelMED.slots f | f n = BorelMED.code g n}.Infinite :=
  BorelMED.untangled h

example : ∃ E : (ℕ → ℕ) → (ℕ → ℕ), Measurable E ∧ Function.Injective E ∧
    (∀ f g, f ≠ g → {n | E f n = E g n}.Finite) ∧
    ∀ h : ℕ → ℕ, ∃ f, {n | h n = E f n}.Infinite :=
  ⟨BorelMED.modify,BorelMED.measurable_modify,BorelMED.modify_injective,
    fun _ _ ne => BorelMED.modify_ed ne,BorelMED.spanned⟩

example : ∃ F : Set (ℕ → ℕ), MeasurableSet F ∧ #F = 𝔠 ∧ F.Pairwise ED ∧
    ∀ f : ℕ → ℕ, ∃ g ∈ F, {n | f n = g n}.Infinite := by
  obtain ⟨F,hm,hb,hs⟩ := exists_borel_maximalED
  exact ⟨F,hb,hs,hm.1,hm.2⟩

end BorelMEDConsumers

section ClosedMEDConsumers
open MADTheory Invariants

example {F : Set (ℕ → ℕ)} (h : MeasurableSet F) :
    ∃ R : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsClosed R ∧ (∀ x, x ∈ F ↔ ∃ y, (x,y) ∈ R) ∧
      ∀ x y z, (x,y) ∈ R → (x,z) ∈ R → y = z :=
  BorelMED.ClosedWitness.of_borel h

example {F : Set (ℕ → ℕ)} (h : MaximalED F) (hb : MeasurableSet F) :
    ∃ G : Set (ℕ → ℕ), IsClosed G ∧ G.Pairwise ED ∧ #G = #F := by
  obtain ⟨G,hc,hm,he⟩ := closed_lift_maximalED h hb
  exact ⟨G,hc,hm.1,he⟩

example : ∃ F : Set (ℕ → ℕ), IsClosed F ∧ #F = 𝔠 ∧ F.Pairwise ED ∧
    ∀ f : ℕ → ℕ, ∃ g ∈ F, {n | f n = g n}.Infinite := by
  obtain ⟨F,hc,hm,he⟩ := exists_closed_maximalED
  exact ⟨F,hc,he,hm.1,hm.2⟩

end ClosedMEDConsumers

section MadWeakTightConsumers
open MADTheory Invariants

example : ∃ S, ColumnSplitting S ∧ #S = R0.splittingNumber :=
  exists_minimum_columnSplitting

example {D : Set (Set ℕ)} (ha : R0.AlmostDisjoint D) (hc : D.Countable)
    (h : R0.splittingNumber ≤ boundingNumber) (s : ℕ → Set ℕ) :
    ∃ A, D ⊆ A ∧ MAD A ∧ ((∀ n, ¬ InIdeal A (s n)) →
      ∃ b ∈ A, b ⊆ (⋃ n, s n) ∧ {n | (s n ∩ b).Infinite}.Infinite) := by
  obtain ⟨A,hD,_,_,hm,_,hp⟩ := weakly_tight_separable_extension h ha hc
  exact ⟨A,hD,hm,hp s⟩

example (h : R0.splittingNumber = boundingNumber) :
    ∃ A : Set (Set ℕ), WeaklyTight A ∧ CompletelySeparable A ∧ #A = 𝔠 := by
  obtain ⟨A,wt,cs,_,he⟩ := weakly_tight_of_s_le_b h.le
  exact ⟨A,wt,cs,he⟩

example (h : R0.splittingNumber = ℵ₁) :
    ∃ A : Set (Set ℕ), WeaklyTight A ∧ MAD A ∧ #A = 𝔠 := by
  obtain ⟨A,wt,_,hm,he⟩ := weakly_tight_of_s_le_b (h.le.trans almostDisjointness_bounds.1)
  exact ⟨A,wt,hm,he⟩

end MadWeakTightConsumers

section NoKatetovTopConsumers
open MADTheory Invariants SetIdeal

example (h : R0.splittingNumber ≤ boundingNumber) {B : Set (Set ℕ)} (hb : MAD B) :
    ∃ A, MAD A ∧ ∀ f : ℕ → ℕ, ∃ s, InIdeal A s ∧ ¬ InIdeal B (f ⁻¹' s) := by
  classical
  obtain ⟨A,_,_,hm,_,hk⟩ := exists_not_katetov_below h hb
  refine ⟨A,hm,fun f => ?_⟩
  by_contra! hn
  exact hk ⟨f,hn⟩

example {D : Set (Set ℕ)} (h : R0.splittingNumber ≤ boundingNumber)
    (ha : R0.AlmostDisjoint D) (hc : D.Countable)
    (B : ℕ → Set (Set ℕ)) (hb : ∀ n, MAD (B n)) :
    ∃ A, D ⊆ A ∧ WeaklyTight A ∧ CompletelySeparable A ∧ #A = 𝔠 ∧
      ∀ n, ¬ Katetov (generatedIdeal A) (generatedIdeal (B n)) := by
  obtain ⟨A,sub,wt,cs,_,he,_,hn⟩ := avoid_katetov_targets h ha hc B
    (mk_nat.trans_le aleph0_le_continuum) hb
  exact ⟨A,sub,wt,cs,he,hn⟩

example (h : R0.splittingNumber ≤ boundingNumber) :
    ¬ ∃ B : Set (Set ℕ), MAD B ∧
      ∀ A : Set (Set ℕ), MAD A → Katetov (generatedIdeal A) (generatedIdeal B) :=
  no_katetov_top_of_s_le_b h

end NoKatetovTopConsumers

example {F : Set (ℕ → ℕ)} (h : MADTheory.TightED F) :
    MADTheory.VanDouwen F ∧ ¬ MeasureTheory.AnalyticSet F :=
  ⟨h.stronglyMADED.vanDouwen, h.stronglyMADED.not_analytic⟩

example {F : Set (ℕ → ℕ)} (h : MADTheory.TightED F) {ι : Type} [Countable ι]
    (v : ι → Set (ℕ × ℕ)) (hyp : ∀ i, MADTheory.EDTrees.TailEscapes F (v i)) :
    ∃ g ∈ F, ∀ i N, ∃ n ≥ N, (n, g n) ∈ v i :=
  h.stronglyMADED.relations v hyp

example (ma : MADTheory.EDMartin.SigmaCenteredMA) :
    ∃ D : Set (ℕ → ℕ), #D = 𝔠 ∧ MADTheory.TightED D ∧ Invariants.MaximalED D := by
  obtain ⟨D,_,size,h⟩ := MADTheory.tightED_of_martin (F := ∅) ma
    (by simp) (by simpa using (aleph0_pos.trans aleph0_lt_continuum :
      (0 : Cardinal.{0}) < 𝔠))
  exact ⟨D,size,h,h.maximal⟩
section CohenED
open MADTheory Forcing Forcing.EDNames

-- A literal countable binary Cohen preorder.
private abbrev BinaryCondition :=
  (OrderDual {s : Finset (ℕ × Bool) //
    ∀ n b c, (n,b) ∈ s → (n,c) ∈ s → b = c})

example {F : Set (ℕ → ℕ)} (h : StronglyMADED F)
    (w : ℕ → ℕ → ℕ → Completion BinaryCondition) (hw : ∀ i, PartitionName (w i))
    {p : Completion BinaryCondition} (pos : ∀ i, Positive F p (w i)) :
    ∃ g ∈ F, ∀ i, p ≤ agree (w i) g := by
  haveI : Countable BinaryCondition := by
    have hi : Function.Injective (fun r : BinaryCondition => (OrderDual.ofDual r).val) :=
      fun _ _ e => congrArg OrderDual.toDual (Subtype.ext e)
    exact hi.countable
  exact (EDNames.countable_tables BinaryCondition).preserves_strong cone_dense h w hw pos

example {I : Type} {F : Set (ℕ → ℕ)} (h : StronglyMADED F)
    {v : ℕ → ℕ → Completion (Cohen.Poset I)} (hv : PartitionName v) :
    (⨅ f : F, tailValue different (checkName _ f.val) v) = ⊥ :=
  Cohen.preserves_maximal_ed h hv
end CohenED

section AddED
open Forcing Forcing.EDNames MADTheory

example {κ : Type} {F : Set (ℕ → ℕ)} (h : TightED F)
    {v : ℕ → ℕ → Completion (Cohen.Bits (κ × ℕ))} (hv : PartitionName v) :
    (⨅ f : F, tailValue different (checkName _ f.val) v) = ⊥ :=
  Cohen.binary_tables.preserves_maximal cone_dense h.stronglyMADED hv
end AddED
section AnalyticED
open Forcing Forcing.EDNames Invariants MADTheory

example : ∃ F : Set (ℕ → ℕ), IsClosed F ∧ MaximalED F ∧ #F = 𝔠 ∧
    ∃ w : ℕ → ℕ → Sacks.Algebra, PartitionName w ∧
      ∀ g ∈ F, tailValue different (checkName Sacks.Algebra g) w = ⊤ := by
  obtain ⟨F, hc, hm, size⟩ := exists_closed_maximalED
  exact ⟨F, hc, hm, size, analytic_destroyed_sacks hm hc.measurableSet.analyticSet⟩
end AnalyticED
section SacksED
open MADTheory Forcing Forcing.EDNames

example {F : Set (ℕ → ℕ)} (h : StronglyMADED F)
    (w : ℕ → ℕ → ℕ → Sacks.Algebra) (hw : ∀ i, PartitionName (w i))
    (p : Sacks.Algebra) (pos : ∀ i, Positive F p (w i)) :
    p ≤ ⨆ g ∈ F, ⨅ i, agree (w i) g :=
  Sacks.preserves_strong_ed h w hw p pos
end SacksED

section SacksEDTrees
open Forcing Forcing.EDNames MADTheory
example {F : Set (ℕ → ℕ)} (h : TightED F)
    (w : ℕ → List ℕ → Sacks.Algebra) (p : Sacks.Algebra) (pos : ∀ i, PositiveTree F p (w i)) :
    p ≤ ⨆ g ∈ F, ⨅ i, diagValue g (w i) :=
  Sacks.preserves_tight_ed h w p pos
end SacksEDTrees

section MadMillerED
open MADTheory Forcing Forcing.EDNames

example {F : Set (ℕ → ℕ)} (h : StronglyMADED F)
    (w : ℕ → ℕ → ℕ → MadMiller.Algebra) (hw : ∀ i, PartitionName (w i))
    (p : MadMiller.Algebra) (pos : ∀ i, Positive F p (w i)) :
    p ≤ ⨆ g ∈ F, ⨅ i, agree (w i) g :=
  MadMiller.preserves_strong_ed h w hw p pos
end MadMillerED

section MadMillerEDTrees
open Forcing Forcing.EDNames MADTheory
example {F : Set (ℕ → ℕ)} (h : TightED F)
    (w : ℕ → List ℕ → MadMiller.Algebra) (p : MadMiller.Algebra) (pos : ∀ i, PositiveTree F p (w i)) :
    p ≤ ⨆ g ∈ F, ⨅ i, diagValue g (w i) :=
  MadMiller.preserves_tight_ed h w p pos
end MadMillerEDTrees
section EDCategoryBound
open MADTheory MADTheory.EDCategory Invariants Invariants.Cichon
open Invariants.Localization SetIdeal

example {ι : Type} (h : #ι < covering category)
    (s : ι → Set ℕ) (hs : ∀ i, (s i).Infinite) (u : ι → ℕ → ℕ) :
    ∃ g : ℕ → ℕ, ∀ i, {n ∈ s i | u i n = g n}.Infinite :=
  partialMatches_iff.mpr h s hs u

example {ι : Type} (h : #ι < Relational.dominating ED)
    (S : ι → Wide) : ∃ g, ∀ i, Hits g (S i).val :=
  wide_iff.mpr (h.trans_eq dominating_ED) S

example {ι : Type} (h : #ι = covering category) :
    ∃ S : ι → Wide, ∀ g, ∃ i, Avoid (S i).val g := by
  have bad := mt (wide_iff (ι := ι)).mp (not_lt.mpr h.ge)
  push Not at bad
  exact bad
end EDCategoryBound
section EDDestruction
open Invariants Forcing Forcing.EDDestruction

example {I : Type} [Nonempty I] :
    ∃ v : ℕ → ℕ → Random.Product.Algebra I, PartitionName v ∧
      ∀ F, MaximalED F → misses v F = ⊤ :=
  random.simultaneous

example (v : ℕ → ℕ → Mathias.Algebra)
    (h : ∀ F, MaximalED F → #F = edNumber → misses v F = ⊤) :
    allOld v = ⊤ := by
  rw [allOld_minimum]
  exact top_unique (le_iInf fun F => le_iInf fun hF => le_iInf fun e => (h F hF e).ge)
end EDDestruction
example (h : R0.splittingNumber ≤ MADTheory.almostDisjointnessNumber) :
    ∃ M, MADTheory.ShelahSaturated M ∧ ¬ MADTheory.CompletelySeparable M := by
  obtain ⟨A, hA, _⟩ := MADTheory.completely_separable_of_s_le_a h
  exact ⟨_, hA.shelahSaturated.insert_common 0⟩

example {A : Set (Set ℕ)} (ha : MADTheory.ShelahSaturated A) (ht : MADTheory.Tight A)
    (R : Set (Set ℕ)) (hr : #R < 𝔠) :
    ∃ M, A ∩ R ⊆ M ∧ MADTheory.CompletelySeparable M ∧ MADTheory.Tight M := by
  obtain ⟨f, _, keep, eq, cs⟩ := ha.rectify R hr
  refine ⟨range f, fun a h => ⟨⟨a, h.1⟩, keep ⟨a, h.1⟩ h.2⟩, cs, cs.1, fun s hs => ?_⟩
  obtain ⟨b, mem, hit⟩ := ht.2 s (fun n => mt (eq _).mpr (hs n))
  exact ⟨b, (eq _).mpr mem, hit⟩
example {B : Set (Set (Set ℕ))} (ha : ADFamily (⋃₀ B))
    (hc : ∀ D ∈ B, MADTheory.IsAnalyticFamily D) (hb : #B < Invariants.distributivityNumber) :
    FrechetUrysohnSpace (OnePoint (TBE.PsiSpace (⋃₀ B))) ∧
      SequentialSpace (TBE.PsiSpace.Franklin.adSpace (⋃₀ B)) := by
  have h := MADTheory.nowhereMAD_of_analytic_cover ha hc hb
  exact ⟨(TBE.PsiSpace.Franklin.frechet_iff_nowhereMAD ha).mpr h,
    (TBE.PsiSpace.Franklin.adSpace_sequential_iff_nowhereMAD ha).mpr h⟩

example {A : Set (Set ℕ)} (hm : MAD A) :
    SequentialSpace (OnePoint (TBE.PsiSpace A)) ∧
      ¬ SequentialSpace (TBE.PsiSpace.Franklin.adSpace A) :=
  ⟨TBE.PsiSpace.Franklin.sequential hm.1.2,fun h => nowhereMAD_not_MAD hm.1
    ((TBE.PsiSpace.Franklin.adSpace_sequential_iff_nowhereMAD hm.1.2).mp h) hm⟩

example {A : Set (Set ℕ)} (hm : MAD A) {s : Set ℕ} (hs : ¬ InIdeal A s) :
    ∃ t ⊆ s, ∃ D E : Set (Set t), Disjoint D E ∧ MAD (D ∪ E) ∧
      NowhereMAD D ∧ NowhereMAD E := by
  obtain ⟨t,ht,_,hm',D,E,hd,he,hD,hE⟩ := MADTheory.Simon.partitionable_restriction hm hs
  exact ⟨t,ht,D,E,hd,he.symm ▸ hm',hD,hE⟩

example : ∃ A B : Set (Set ℕ), Disjoint A B ∧ MAD (A ∪ B) ∧
    FrechetUrysohnSpace (OnePoint (TBE.PsiSpace A)) ∧
    FrechetUrysohnSpace (OnePoint (TBE.PsiSpace B)) ∧
    ¬ FrechetUrysohnSpace (OnePoint (TBE.PsiSpace A) × OnePoint (TBE.PsiSpace B)) := by
  obtain ⟨A,B,hd,hm,hA,hB⟩ := MADTheory.Simon.exists_partitioned_mad
  exact ⟨A,B,hd,hm,(TBE.PsiSpace.Franklin.frechet_iff_nowhereMAD hA.1).mpr hA,
    (TBE.PsiSpace.Franklin.frechet_iff_nowhereMAD hB.1).mpr hB,
    TBE.PsiSpace.Franklin.product_not_frechet hm⟩
section MadSpectrumLimits
open MADTheory

example {κ : Cardinal.{0}} (h : κ.IsSingular)
    (hl : sSup (madCardinals ∩ Iio κ) = κ) : κ ∈ madCardinals :=
  spectrum_singular_limit h hl

example {A : Set (Set ℕ)} (ha : MAD A) (k : A → Cardinal.{0}) (hk : ∀ a, k a ∈ madCardinals) :
    ∃ M, MAD M ∧ ∀ a : A, ¬ InIdeal M a.val ∧ MAD (traceFamily M a.val) ∧
      #(traceFamily M a.val) = k a :=
  spectrum_local ha k hk

end MadSpectrumLimits
section PsiNormality
open TBE TBE.PsiSpace

example {A : Set (Set ℕ)} (hm : MAD A) : ¬ NormalSpace (PsiSpace A) :=
  not_normal_of_mad hm

example {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A)
    (h : NormalSpace (PsiSpace A)) : (2 : Cardinal) ^ #A = 𝔠 ∧ NowhereMAD A :=
  ⟨normal_power ha h,normal_nowhereMAD ha.2 h⟩

end PsiNormality

section PsiQSets
open TBE TBE.PsiSpace

example {κ : Cardinal.{0}} (hk : ℵ₀ < κ) :
    (∃ A, ADFamily A ∧ NormalSpace (PsiSpace A) ∧ #A = κ) ↔
      ∃ X, QSet X ∧ #X = κ :=
  normal_iff_qSet_card hk

example {X : Set (ℕ → Bool)} (h : QSet X) :
    ADFamily (Branch.family X) ∧ NormalSpace (PsiSpace (Branch.family X)) :=
  ⟨Branch.ad X,Branch.normal_of_gdelta h.2⟩

end PsiQSets
section MadCommonLower
open MADTheory SetIdeal

example {ι : Type} {B : ι → Set (Set ℕ)} (ht : #ι ≤ 𝔠) (hb : ∀ i, MAD (B i)) :
    ∃ U : Set (Set ℕ), MAD U ∧ #U = 𝔠 ∧ ∀ i, Katetov (generatedIdeal U) (generatedIdeal (B i)) := by
  obtain ⟨U,h,e,p⟩ := mad_common_lower B ht hb
  exact ⟨U,h,e,fun i => (p i).2.katetov⟩

end MadCommonLower

section MadDescent
open MADTheory SetIdeal

example {A : Set (Set ℕ)} (ha : MAD A) :
    ∃ B : Set (Set ℕ), MAD B ∧ Katetov (generatedIdeal B) (generatedIdeal A) ∧
      ¬ Katetov (generatedIdeal A) (generatedIdeal B) := by
  obtain ⟨B,h,_,r,g⟩ := mad_strict_refinement ha
  exact ⟨B,h,⟨id,r.identity ha⟩,g.2⟩

end MadDescent

open Forcing MADTheory in
example {B : Type} [CompleteBooleanAlgebra B] {A : Set (Set ℕ)}
    {P : Set ℕ → Set (Set ℕ)} (h : MAD A) (hp : ∀ a ∈ A, MaximalOn (P a) a) :
    (∀ v : ℕ → B, InfiniteName v →
      (⨅ a : refinement A P, finiteOn v a.val) = ⊥) ↔
      (∀ v : ℕ → B, InfiniteName v → (⨅ a : A, finiteOn v a.val) = ⊥) ∧
        ∀ a ∈ A, PreservesOn (⊤ : B) (P a) a := by
  rw [← preservesOn_top_iff,preservesOn_refinement_iff h.1.2
    (fun a ha => (hp a ha).2.1),preservesOn_top_iff]

open Forcing MADTheory in
example {A : Set (Set ℕ)} {P : Set ℕ → Set (Set ℕ)} (h : MAD A)
    (hp : ∀ a ∈ A, MaximalOn (P a) a) (hf : ∀ a ∈ A, (P a).Finite) :
    CohenIndestructible (refinement A P) ↔ CohenIndestructible A := by
  simp only [CohenIndestructible,refinement_mad h hp,h,true_and,← preservesOn_top_iff]
  exact preservesOn_finite_refinement h.1.2 hp hf
example {A : Set (Set ℕ)} (h : MADTheory.Tight A)
    {T : Set (List ℕ)} (ht : MADTheory.PositiveBranching A T) :
    ∃ x : ℕ → ℕ, (∀ n, Forcing.MadMiller.path x n ∈ T) ∧ ¬ InIdeal A (range x) :=
  (MADTheory.PlusRamsey.of_tight h).2 _ ht

example (h : MADTheory.almostDisjointnessNumber < Invariants.dominatingNumber) :
    ∃ A : Set (Set ℕ), MAD A ∧ MADTheory.PlusRamsey A := by
  obtain ⟨A,hA,_,h⟩ := MADTheory.PlusRamsey.exists_of_a_lt_d h
  exact ⟨A,hA,h⟩

example : ∃ X : MADTheory.SIndex → Set ℕ,
    MADTheory.PositiveSplitters (range X) ∧ MADTheory.PlusRamsey.TreeSplitting (range X) :=
  MADTheory.PlusRamsey.joint_tree_splitters

example {p : MADTheory.PlusRamsey.Chart} {U : Set (Set ℕ)}
    (hp : p.Rising) (hs : #U < Invariants.dominatingNumber)
    (h : ∀ a ∈ U, p.Thin a) :
    ∃ q : MADTheory.PlusRamsey.Chart, q.Refines p ∧ ∀ y, q.Through y →
      ¬ InIdeal U (range y) :=
  MADTheory.PlusRamsey.Chart.avoid hp hs (fun a ha => (h a ha).small)

example {A : Set (Set ℕ)} {T : Set (List ℕ)} (cs : MADTheory.CompletelySeparable A)
    (pr : MADTheory.PlusRamsey A) (h : MADTheory.PositiveBranching A T) :
    ∃ x : ℕ → ℕ, (∀ n, Forcing.MadMiller.path x n ∈ T) ∧ #{a ∈ A | a ⊆ range x} = 𝔠 :=
  MADTheory.PlusRamsey.continuum_branch cs pr h
example : SetIdeal.Tall SetIdeal.dyadicWidth ∧ SetIdeal.FSigma SetIdeal.dyadicWidth :=
  ⟨SetIdeal.dyadic_tall, SetIdeal.dyadic_fsigma⟩
example : SetIdeal.Tall Forcing.Sacks.trace := Forcing.Sacks.tall_trace
example : SetIdeal.Tall SetIdeal.wtIdeal := SetIdeal.tall_wt
section MadRefinement
open MADTheory SetIdeal

example {A : Set (Set ℕ)} (ha : MAD A) :
    ∃ E : Set (Set (Set ℕ)), #E = 𝔠 ∧ E.Pairwise KatetovIncomparable ∧
      ∀ U ∈ E, MAD U ∧ Katetov (generatedIdeal U) (generatedIdeal A) := by
  obtain ⟨E,e,p,h⟩ := katetov_antichain_below ha
  exact ⟨E,e,p,fun U m => ⟨(h U m).1,(h U m).2.2.2⟩⟩

end MadRefinement

section KatetovCardinals
open MADTheory MADTheory.KatetovCones

example {A : Set (Set ℕ)} (ha : MAD A) :
    #(above A) = 2 ^ #A ∧ #(below A) = 2 ^ 𝔠 :=
  ⟨(upper_and_equivalence_size ha).2,below_size ha⟩

end KatetovCardinals

section MadKatetovIncomparable
open MADTheory Invariants

example {A : Set (Set ℕ)} (h : boundingNumber = 𝔠) (ha : MAD A) :
    ∃ B, MAD B ∧ KatetovIncomparable B A := incomparable_of_b_eq_c h ha

end MadKatetovIncomparable

section MadAntichain
open MADTheory Invariants

example (h : R0.splittingNumber ≤ boundingNumber) :
    ∃ E : Set (Set (Set ℕ)), #E = Order.succ 𝔠 ∧ E.Pairwise KatetovIncomparable ∧
      ∀ A ∈ E, MAD A ∧ #A = 𝔠 := katetov_antichain_of_s_le_b h

end MadAntichain
section MadStarOrder
open MADTheory SetIdeal

example {A B : Set (Set ℕ)} (t : KatetovStar A B) (h : ⋃₀ A = Set.univ) :
    Katetov (generatedIdeal A) (generatedIdeal B) :=
  t.katetov h

end MadStarOrder

section PsiTopOrder
open TBE.PsiSpace MADTheory SetIdeal

example {A B : Set (Set ℕ)} (ha : MAD A) (hb : MAD B)
    (h : PsiBelow A B) : Katetov (generatedIdeal A) (generatedIdeal B) :=
  h.katetov ha hb

end PsiTopOrder
section PsiRemainder
open TBE.PsiSpace MADTheory

example {A : Set (Set ℕ)} (h : MAD A) (c : IsConnected (remainder A))
    (B : Set A) (D : Set ℕ) (p : Partitions B D) (pos : ¬ InIdeal A D) :
    InIdeal A Dᶜ :=
  ((no_partitioner_iff_connected h).mp c B D p).resolve_left pos

end PsiRemainder
section MadLuzin
open MADTheory

example : ∃ A : Set (Set ℕ), #A = ℵ₁ ∧ InseparableAD A ∧ ¬ AntiLuzin A := by
  obtain ⟨A,e,h⟩ := Luzin.exists_inseparable
  exact ⟨A,e,h,h.not_anti⟩

end MadLuzin

section PsiLuzin
open TBE TBE.PsiSpace MADTheory

example {A : Set (Set ℕ)} {f : Luzin.Index → Set ℕ}
    (hf : Luzin.Star f) (sub : range f ⊆ A) : ¬ NormalSpace (PsiSpace A) :=
  not_normal_of_inseparable sub hf.sequence.inseparable

example (X : Set (ℕ → Bool)) : AntiLuzin (Branch.family X) := Branch.antiLuzin X

end PsiLuzin

open MADTheory.BranchFans in
example {A : Set (Set ℕ)} (ha : ADFamily A) (hs : seed ⊆ A) (hb : branches ⊆ A) :
    ¬ MADTheory.PlusRamsey A := not_ramsey ha hs hb

open MADTheory in
example (h : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ ¬ PlusRamsey A ∧
      (∀ J : SetIdeal ℕ, SetIdeal.Admissible J → SetIdeal.FSigma J → ¬ SetIdeal.SmallFamily J A) := by
  obtain ⟨A,ha,hl,hn⟩ := laflamme_not_plus_ramsey_ch h
  exact ⟨A,ha,hn,laflamme_iff.mp hl⟩

open MADTheory in
example {A : Set (Set ℕ)} (hp : PairSeparators A) (ha : ADFamily A) :
    NowhereMAD A := hp.nowhere ha

open MADTheory in
example (h : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set (Set ℕ), WeaklyTight A ∧ ¬ PlusRamsey A := by
  obtain ⟨A,_,hw,hn⟩ := weakly_tight_not_plus_ramsey_ch h
  exact ⟨A,hw,hn⟩
open Forcing in
example :
    ∃ A, MAD A ∧ #A = 𝔠 ∧ ¬ MADTheory.PlusRamsey A ∧
      ∀ (B : Type) [CompleteBooleanAlgebra B] (p : B),
        Sacks.Destroys (generatedIdeal A) p ↔ BranchCodes.AddsReal p :=
  BranchCodes.zfc

open MADTheory Forcing in
example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A, MAD A ∧ ¬ MADTheory.PlusRamsey A ∧
      Forcing.MadBounding.Survives Forcing.Sacks.Algebra A ∧
      Forcing.MadBounding.Survives Forcing.Random.Algebra A :=
  Forcing.MadBounding.sacks_random_ch ch
example {J : SetIdeal ℕ} (h : J.FSigma) (p : J.Admissible) :
    ¬ SetIdeal.Katetov SetIdeal.densityZero J :=
  h.not_densityZero p
section Mrowka
open TBE.PsiSpace MADTheory

example : ∃ A, MAD A ∧ #A = 𝔠 ∧
    ∀ (S : Set A) (D : Set ℕ), Partitions S D → S.Finite ∨ (Sᶜ : Set A).Finite := by
  obtain ⟨A,⟨h,⟨x,m⟩⟩,sz⟩ := exists_mrowka
  refine ⟨A,h,sz,(connected_iff_no_split h).mp ?_⟩
  rw [m]
  exact isConnected_singleton

end Mrowka
open TBE in
example {p : FreeUltra} {A : Set (Set ℕ)} (ham : MAD A) (hs : #A < p.pseudoNumber) :
    PPseudocompact p (PsiSpace A) :=
  Exp.pPseudo_iff.mp (PsiSpace.pPseudo_of_lt_internal ham hs)

open TBE in
example {p : FreeUltra} {A : Set (Set ℕ)} (hr : (𝔠 : Cardinal.{0}).IsRegular)
    (hb : p.ChainBase 𝔠) (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ B, A ⊆ B ∧ MAD B ∧ Pseudocompact (Exp (PsiSpace B)) :=
  PsiSpace.hyperspace_extension_of_internal (p.simple_iff.mpr ⟨hr,hb⟩) ha hc
open MADTheory.TraceTest in
example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ MemberTight A ∧ ¬ R0.FinIntersecting A := by
  obtain ⟨f,_,hm,ht,_,hk,_⟩ := tight_clubs_ch ch
  exact ⟨_,hm,ht,by simpa only [image_univ] using hk univ IsClub.univ⟩
open Forcing Forcing.MadCohenTraces in
example {A : Set (Set ℕ)} {C : FinSequence ℕ} (hf : MADTheory.TraceTest.Full C A)
    (v : ℕ → Completion (Cohen.Poset (ℕ × ℕ))) :
    infiniteValue v ⊓ centeredValue C A v = ⊥ :=
  cohen hf v
open MADTheory MADTheory.ShelahPlate Invariants in
example (a : almostDisjointnessNumber < R0.splittingNumber)
    (p : HasP) : ∃ A, CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  shelah_theorem30 a p

open MADTheory MADTheory.ShelahPlate Invariants in
example (p : almostDisjointnessNumber < R0.splittingNumber → HasP)
    {B : Set (Set ℕ)} (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  complete_under_P p hb hc
open MADTheory MADTheory.ShelahPlate Invariants in
open scoped Ordinal in
example (l : R0.splittingNumber < ℵ_ ω) {B : Set (Set ℕ)}
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_below_aleph_omega l hb hc
section PositiveReservoirs
open Forcing Forcing.HappyMathias MADTheory

example {A : Set (Set ℕ)} (h : MAD A) :
    InfiniteName (points (generatedIdeal A)) ∧
      ∀ a ∈ A, finiteOn (points (generatedIdeal A)) a = ⊤ :=
  ⟨infiniteValue_iff.mp (positive_mad h).1,(positive_mad h).2.1⟩

example {J : SetIdeal ℕ} (hj : J.Admissible) (hu : J.IsUltrafilterDual)
    (hs : SetIdeal.Selective J.dual) {B : Type} [CompleteBooleanAlgebra B] (x : ℕ → B)
    (hi : InfiniteName x) (hm : ∀ a : Set ℕ, J.Small (· ∈ a) → finiteOn x a = ⊤) :
    genericValue J x = ⊤ :=
  top_unique (of_pseudointersection ((SetIdeal.happy_iff_selective hj hu).mpr hs)
    hu (infiniteValue_iff.mpr hi).ge (fun a ha => (hm a ha).ge))

end PositiveReservoirs
section PositiveMaster
open Forcing MADTheory

example {A : Set (Set ℕ)} (h : MAD A) :
    CCC (MadMathias.Poset A univ) ∧
    ProperOnClub (HappyMathias.Condition (generatedIdeal A)) ∧
      ¬ CCC (HappyMathias.Condition (generatedIdeal A)) :=
  ⟨(MadMathias.sigmaCentered A univ).sigmaLinked.knaster.ccc,
    HappyMathias.proper_not_ccc h.1⟩

end PositiveMaster

section HappyRapid
open Forcing Forcing.HappyMathias MADTheory

example {A : Set (Set ℕ)} (h : MAD A) {B : Type} [CompleteBooleanAlgebra B]
    (x y : ℕ → B) {b : B} (g : b ≤ genericValue (generatedIdeal A) y)
    (i : b ≤ infiniteValue x) (s : b ≤ subsetValue x y) :
    ∃ v : ℕ → ℕ → B, PartitionName v ∧ ∀ f, b ≤ leStar (checkName B f) v :=
  (rapid_subsets (generated_happy h.1) g i s).2

end HappyRapid
section RamseyTests
open Forcing Forcing.HappyMathias

example {J : SetIdeal ℕ} (hj : J.Admissible) (hu : J.IsUltrafilterDual) :
    J.MeetsTallGaunt ↔ ∀ (x y : ℕ → Completion (Condition J)),
      genericValue J x ⊓ infiniteValue y ⊓ subsetValue y x ≤ genericValue J y :=
  (SetIdeal.happy_iff_meets_tall_gaunt hj hu).symm.trans (happy_iff_hereditary hj hu)

example {A : Set (Set ℕ)} (ha : MeasureTheory.AnalyticSet (MADTheory.adCodes A)) :
    MeasureTheory.AnalyticSet (SetIdeal.codes (generatedIdeal A)) :=
  MADTheory.analytic_generated ha

end RamseyTests
section AnalyticPEnvelope
open SetIdeal MeasureTheory

example {J : SetIdeal ℕ} (hj : Admissible J) (h : FiniteSquareLike J)
    (I : SetIdeal ℕ) (hi : Admissible I) (a : AnalyticSet (codes I)) (p : PIdeal I) :
    ¬ KatetovBlass J I :=
  (noPEnvelope_iff_katetovBlass hj).mp h.noPEnvelope I hi a p

end AnalyticPEnvelope
section SquareRandomSacks
open SetIdeal MADTheory Forcing

example {A : Set (Set ℕ)} (ha : MAD A) (n : NoPEnvelope (generatedIdeal A))
    (v : ℕ → Sacks.Algebra) (hv : ⊤ ≤ infiniteValue v) :
    (⨅ a : A, finiteOn v a.val) = ⊥ :=
  Sacks.preserves_noP_mad ha.1 n (le_top.trans hv) (fun a m => iInf_le _ (⟨a,m⟩ : A))

example {X : Type} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ] {A : Set (Set ℕ)}
    (h : FiniteSquareLike (generatedIdeal A))
    (v : ℕ → Completion (Random.Poset μ)) (hv : ⊤ ≤ infiniteValue v) :
    (⨅ a : A, finiteOn v a.val) = ⊥ :=
  Random.square_preserves_mad h (le_top.trans hv) (fun a m => iInf_le _ (⟨a,m⟩ : A))

end SquareRandomSacks
section MadRandomTrace
open SetIdeal MADTheory Forcing

example {A : Set (Set ℕ)} (ad : R0.AlmostDisjoint A)
    (h : NoPEnvelope (generatedIdeal A))
    (W : Set (List Bool)) (big : Positive Random.trace W) (f : W → ℕ) :
    ∃ a : Set ℕ, InIdeal A a ∧ Positive Random.trace (Subtype.val '' (f ⁻¹' a)) :=
  Random.hit_test (J := generatedIdeal A) (fun _ _ i m =>
    Random.noP_orthogonal_bot h i m) (generated_admissible ad) W big f
end MadRandomTrace

open InfinitaryCombinatorics Forcing Cardinal in
example (add : SetIdeal.additivity Invariants.Cichon.nullIdeal = 𝔠) :
    ∃ A : Set (Set ℕ), MAD A ∧ #A = 𝔠 ∧
      (∀ v : ℕ → Forcing.Random.Algebra, Forcing.InfiniteName v →
        (⨅ a : A, Forcing.finiteOn v a.val) = ⊥) ∧
      ∃ w : ℕ → Forcing.MadMiller.Algebra, Forcing.InfiniteName w ∧
        (⨅ a : A, Forcing.finiteOn w a.val) ≠ ⊥ := by
  obtain ⟨A,h,sz,keep,lose⟩ := Forcing.Random.MillerSeparation.separation add
  exact ⟨A,h,sz,fun v hv => keep v _ (le_top.trans (Forcing.infiniteValue_iff.mpr hv).ge)
    (fun a ha => iInf_le _ (⟨a,ha⟩ : A)),lose⟩
open Forcing MADTheory in
example (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ SetIdeal.StronglyTight (generatedIdeal A) ∧
      ∃ x : ℕ → Random.Algebra, InfiniteName x ∧ (⨅ a : A, finiteOn x a.val) = ⊤ := by
  obtain ⟨A,mad,strong,_,inf,avoid,_⟩ := strong_random_ch ch
  exact ⟨A,mad,strong,Random.Harmonic.name,inf,avoid⟩
namespace CheckMadMathiasEDTrees

section MathiasED
open Forcing Forcing.MadMathias Forcing.EDDestruction SetIdeal

example {F : Filter ℕ} [F.NeBot] (hf : F ≤ Filter.cofinite)
    (h : (ofFilter F).FinRamsey) :
    GroundGuess (generators F) ∧ NoDominating (generators F) := by
  have tests := filter_ed_tests hf
  have no := tests.2.1.mpr h
  exact ⟨tests.2.2.mp no,no.noDominating (proper_filter hf)⟩

example {A : Set (Set ℕ)}
    (bad : ¬ (generatedIdeal A).FinSelective) :
    ∃ v : ℕ → ℕ → Completion (Poset A Set.univ), PartitionName v ∧ allOld v = ⊤ :=
  (value_like A).adds_ed bad

end MathiasED

end CheckMadMathiasEDTrees

section MadConstructions
open MADTheory Invariants

-- Arbitrary analytic family, arbitrary positive set, literal containment.
example {A : Set (Set ℕ)} (ha : ADFamily A)
    (han : MeasureTheory.AnalyticSet {z : ℕ → Bool | {n | z n = true} ∈ A})
    {s : Set ℕ} (hs : ¬ ∃ F : Set (Set ℕ), F.Finite ∧ F ⊆ A ∧
      (s \ ⋃ a ∈ F, a).Finite) :
    ∃ t ⊆ s, t.Infinite ∧ (∀ a ∈ A, (t ∩ a).Finite) ∧ t ∉ A ∧ ADFamily (insert t A) := by
  obtain ⟨t,ht,hi,ho⟩ := (analytic_nowhereMAD ha han).2 s hs
  exact ⟨t,ht,hi,ho,fun h => hi (by simpa using ho t h),ad_insert_orthogonal ha hi ho⟩

-- Independent closed-projection input and the original maximality predicate.
example {A : Set (Set ℕ)} (ha : A.Infinite) (had : ADFamily A)
    (T : Set ((ℕ → Bool) × (ℕ → ℕ))) (ht : IsClosed T)
    (hp : ∀ z, {n | z n = true} ∈ A ↔ ∃ y, (z,y) ∈ T) :
    ¬ ∀ t : Set ℕ, t.Infinite → ∃ a ∈ A, (t ∩ a).Infinite := by
  have han := (adCodes_analytic_iff_closed_projection (A := A)).mpr ⟨T,ht,hp⟩
  exact fun h => not_mad_of_analytic han ⟨⟨ha,had⟩,h⟩

example (h : R0.splittingNumber ≤ almostDisjointnessNumber) :
    ∃ A, CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  obtain ⟨A,hs,hm⟩ := completely_separable_of_s_le_a h
  exact ⟨A,hs,hm,hs.card⟩

example (h : boundingNumber = 𝔠) :
    ∃ A, Tight A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  tight_of_b_eq_c h

example : ∃ F : Set (ℕ → ℕ), #F = 𝔠 ∧ F.Pairwise ED ∧
    ∀ s : Set ℕ, s.Infinite → ∀ f : ℕ → ℕ, ∃ g ∈ F, {n ∈ s | f n = g n}.Infinite := by
  obtain ⟨F,h,hc⟩ := exists_vanDouwen
  exact ⟨F,hc,h⟩

example (k : ℕ → Cardinal.{0}) (hk : ∀ n, k n ∈ madCardinals) :
    (⨆ n, k n) ∈ madCardinals := spectrum_countable_sup k hk

example {A : Set (Set ℕ)} (ha : ADFamily A) (s : Set ℕ) :
    IsCompact (closure (TBE.PsiSpace.nat '' s : Set (TBE.PsiSpace A))) ↔ InIdeal A s :=
  TBE.PsiSpace.compact_closure_iff ha

end MadConstructions
