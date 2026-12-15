import InfinitaryCombinatorics.MAD.Ideal
import InfinitaryCombinatorics.Invariants.PseudoIntersection
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Compactness.Lindelof

/-!
# Mathias's theorem for analytic almost disjoint families

We prove a local form of Mathias, *Happy families* (1977), Corollary 4.7,
in the standard Cantor coding, using the ultrafilter
lemma and the Baire category theorem on a closed Polish core. The countable
escape step is a relative version of the idea of Törnquist, §2.1, Lemma 2.2
(arXiv:1503.07577). This is not his choiceless tree analysis.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set MeasureTheory TopologicalSpace
variable {A : Set (Set ℕ)}

/-- Cantor-space representatives, with the same convention as `SetIdeal.codes`. -/
def adCodes (A : Set (Set ℕ)) : Set (ℕ → Bool) :=
  {z | {n | z n = true} ∈ A}

private theorem polish_cantor : PolishSpace (ℕ → Bool) := by
  letI : MetricSpace (ℕ → Bool) := TopologicalSpace.metrizableSpaceMetric (ℕ → Bool)
  haveI : CompleteSpace (ℕ → Bool) := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  constructor

/-- Equivalence with the closed-projection definition of analyticity. The
empty family is allowed, and the witness coordinate is Baire, not Cantor. -/
theorem adCodes_analytic_iff_closed_projection :
    AnalyticSet (adCodes A) ↔ ∃ T : Set ((ℕ → Bool) × (ℕ → ℕ)),
      IsClosed T ∧ ∀ z, {n | z n = true} ∈ A ↔ ∃ y, (z,y) ∈ T := by
  constructor
  · intro h
    rw [AnalyticSet] at h
    rcases h with he | ⟨f,hf,hr⟩
    · refine ⟨∅,isClosed_empty,fun z => ?_⟩
      change z ∈ adCodes A ↔ _
      simp [he]
    · refine ⟨{p | f p.2 = p.1},isClosed_eq (hf.comp continuous_snd) continuous_fst,fun z => ?_⟩
      change z ∈ adCodes A ↔ _
      rw [← hr]
      rfl
  · rintro ⟨T,ht,hT⟩
    haveI : PolishSpace (ℕ → Bool) := polish_cantor
    have he : adCodes A = Prod.fst '' T := by
      ext z
      change {n | z n = true} ∈ A ↔ _
      rw [hT]
      exact ⟨fun ⟨y,h⟩ => ⟨(z,y),h,rfl⟩,fun ⟨⟨_,y⟩,h,rfl⟩ => ⟨y,h⟩⟩
    rw [he]
    exact ht.analyticSet.image_of_continuousOn continuous_fst.continuousOn

namespace Analytic

variable {U : SetIdeal ℕ} {X : Type*} [TopologicalSpace X]

/-- A countable family of small envelopes. Here containment is literal. -/
def Enveloped (U : SetIdeal ℕ) (f : X → Set ℕ) (V : Set X) : Prop :=
  ∃ C : Set (Set ℕ), C.Countable ∧ (∀ c ∈ C, U.Small (· ∈ c)) ∧
    ∀ x ∈ V, ∃ c ∈ C, f x ⊆ c

/-- Delete the union of all open parts with countable envelopes. Every
remaining nonempty relatively open part then has positive total support. -/
theorem closed_core [SecondCountableTopology X] (U : SetIdeal ℕ) (f : X → Set ℕ) :
    ∃ K : Set X, IsClosed K ∧ Enveloped U f Kᶜ ∧
      ∀ V : Set K, IsOpen V → V.Nonempty → U.Positive (⋃ x ∈ V, f x) := by
  classical
  let good := {V : Set X | IsOpen V ∧ Enveloped U f V}
  let G := ⋃ V : good, V.val
  have hopen : IsOpen G := isOpen_iUnion fun V => V.property.1
  obtain ⟨D,hD,hcover⟩ := eq_open_union_countable (fun V : good => V.val) fun V =>
    V.property.1
  have ex (V : good) : Enveloped U f V.val := V.property.2
  unfold Enveloped at ex
  choose C hc hs he using ex
  let B := ⋃ V ∈ D, C V
  have hb : B.Countable := hD.biUnion fun V _ => hc V
  have hsmall (b) (h : b ∈ B) : U.Small (· ∈ b) := by
    obtain ⟨V,_,hv⟩ := mem_iUnion₂.mp h
    exact hs V b hv
  have henv (x) (h : x ∈ G) : ∃ b ∈ B, f x ⊆ b := by
    rw [show G = ⋃ V ∈ D, V.val from hcover.symm] at h
    obtain ⟨V,hv,hx⟩ := mem_iUnion₂.mp h
    obtain ⟨b,hm,hh⟩ := he V x hx
    exact ⟨b,mem_iUnion₂.mpr ⟨V,hv,hm⟩,hh⟩
  refine ⟨Gᶜ,hopen.isClosed_compl,?_,?_⟩
  · rw [compl_compl]
    exact ⟨B,hb,hsmall,henv⟩
  intro V hv
  obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp hv
  rintro ⟨x,hx⟩ hbad
  let t := ⋃ y ∈ (Subtype.val ⁻¹' W : Set (↥(Gᶜ))), f y
  have hw' : W ∈ good := by
    refine ⟨hw,insert t B,hb.insert t,?_,?_⟩
    · intro b hm
      rcases mem_insert_iff.mp hm with rfl | h
      · exact hbad
      · exact hsmall b h
    · intro y hy
      by_cases h : y ∈ G
      · obtain ⟨b,hm,hh⟩ := henv y h
        exact ⟨b,mem_insert_of_mem _ hm,hh⟩
      · exact ⟨t,mem_insert _ _,fun _ hn => mem_iUnion₂.mpr ⟨⟨y,h⟩,hy,hn⟩⟩
  exact x.property (mem_iUnion.mpr ⟨⟨W,hw'⟩,hx⟩)

/-- Two positive supports for a free ultrafilter meet arbitrarily high. -/
theorem large_inter (hu : U.IsUltrafilterDual)
    (hfin : ∀ s : Set ℕ, s.Finite → U.Small (· ∈ s))
    {s t : Set ℕ} (hs : U.Positive s) (ht : U.Positive t) :
    (s ∩ t).Infinite := by
  have us : s ∈ U.dual := (hu.small_or_compl_small (· ∈ s)).resolve_left hs
  have ut : t ∈ U.dual := (hu.small_or_compl_small (· ∈ t)).resolve_left ht
  exact fun hf => hu.not_small_and_compl_small (· ∈ s ∩ t)
    ⟨hfin _ hf, Filter.inter_mem us ut⟩

/-- If every open piece has large support, arbitrarily large common
coordinates are dense open conditions on pairs of parameters. -/
theorem dense_infinite_inter [PolishSpace X] (hu : U.IsUltrafilterDual)
    (hfin : ∀ s : Set ℕ, s.Finite → U.Small (· ∈ s)) (f : X → Set ℕ)
    (ho : ∀ n, IsOpen {x | n ∈ f x})
    (hp : ∀ V : Set X, IsOpen V → V.Nonempty → U.Positive (⋃ x ∈ V, f x)) :
    Dense {p : X × X | (f p.1 ∩ f p.2).Infinite} := by
  let H (k : ℕ) := ⋃ n : {n : ℕ // k < n},
    {x | n.val ∈ f x} ×ˢ {x | n.val ∈ f x}
  have op (k) : IsOpen (H k) := isOpen_iUnion fun n => (ho n.val).prod (ho n.val)
  have de (k) : Dense (H k) := by
    apply dense_iff_inter_open.mpr
    rintro V hv ⟨⟨x,y⟩,hxy⟩
    obtain ⟨S,T,os,ot,hx,hy,hst⟩ := isOpen_prod_iff.mp hv x y hxy
    obtain ⟨n,⟨hs,ht⟩,hkn⟩ :=
      (large_inter hu hfin (hp S os ⟨x,hx⟩) (hp T ot ⟨y,hy⟩)).exists_gt k
    obtain ⟨a,ha,hna⟩ := mem_iUnion₂.mp hs
    obtain ⟨b,hb,hnb⟩ := mem_iUnion₂.mp ht
    exact ⟨(a,b),hst ⟨ha,hb⟩,mem_iUnion.mpr ⟨⟨n,hkn⟩,hna,hnb⟩⟩
  apply (dense_iInter_of_isOpen_nat op de).mono
  intro p h
  apply infinite_of_forall_exists_gt
  intro k
  obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp h k)
  exact ⟨n.val,hn,n.property⟩

/-- The Polish-parameter form of the countable envelope argument.
Every two distinct values of the parametrization have finite overlap. -/
theorem polish_enveloped [PolishSpace X] (hu : U.IsUltrafilterDual)
    (hfin : ∀ s : Set ℕ, s.Finite → U.Small (· ∈ s))
    (f : X → ℕ → Bool) (hf : Continuous f)
    (hs : ∀ x, U.Small (· ∈ {n | f x n = true}))
    (had : ∀ x y, f x ≠ f y → {n | f x n = true ∧ f y n = true}.Finite) :
    Enveloped U (fun x => {n | f x n = true}) univ := by
  let g (x : X) := {n | f x n = true}
  obtain ⟨K,hk,hc,hp⟩ := closed_core U g
  haveI : PolishSpace K := hk.polishSpace
  have hg (n : ℕ) : IsOpen {x : K | n ∈ g x} :=
    (isOpen_discrete ({true} : Set Bool)).preimage
      (((continuous_apply n).comp hf).comp continuous_subtype_val)
  have hd := dense_infinite_inter hu hfin (fun x : K => g x) hg hp
  have hf' : Continuous (fun x : K => f x) := hf.comp continuous_subtype_val
  have eq : (fun p : K × K => f p.1) = (fun p : K × K => f p.2) := by
    apply Continuous.ext_on hd (hf'.comp continuous_fst) (hf'.comp continuous_snd)
    intro p h
    exact Classical.byContradiction fun he => h (had p.1 p.2 he)
  have he : K = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    let y : K := ⟨x,hx⟩
    apply hp univ isOpen_univ ⟨y,mem_univ _⟩
    apply U.subset_small (hs y)
    intro n hn
    obtain ⟨z,_,hz⟩ := mem_iUnion₂.mp hn
    have e : f z = f y := congrFun eq (z,y)
    change f z n = true at hz
    exact e ▸ hz
  simpa only [he,compl_empty] using hc

/-- Any countable family of small sets can be avoided modulo finite inside
one prescribed large set. This uses only the countable centered case of 𝔭. -/
theorem escape (hu : U.IsUltrafilterDual) (hfin : ∀ s : Set ℕ, s.Finite → U.Small (· ∈ s))
    {s : Set ℕ} (hs : s ∈ U.dual) {C : Set (Set ℕ)}
    (hc : C.Countable) (hsmall : ∀ c ∈ C, U.Small (· ∈ c)) :
    ∃ t ⊆ s, t.Infinite ∧ t ∈ Orthogonal C := by
  let D := insert s ((fun c : Set ℕ => cᶜ) '' C)
  have hd : D.Countable := (hc.image _).insert s
  have hu' : ∀ d ∈ D, d ∈ U.dual := by
    intro d hm
    rcases mem_insert_iff.mp hm with rfl | ⟨c,hc',rfl⟩
    · exact hs
    · rw [SetIdeal.mem_dual,compl_compl]
      exact hsmall c hc'
  have hcent : R0.Centered D := by
    intro E hE hf _
    have h : (⋂ e ∈ E, e) ∈ U.dual :=
      (Filter.biInter_mem hf).mpr fun e he => hu' _ (hE he)
    exact fun he => hu.not_small_and_compl_small (· ∈ ⋂ e ∈ E, e) ⟨hfin _ he,h⟩
  obtain ⟨p,hi,hp⟩ := Invariants.countable_centered_pseudo hd hcent
  refine ⟨p ∩ s,inter_subset_right,?_,?_⟩
  · apply (hi.diff (hp s (mem_insert _ _))).mono
    exact fun x hx =>
      ⟨hx.1,Classical.byContradiction (fun h => hx.2 ⟨hx.1,h⟩)⟩
  · intro c hm
    have hh := hp cᶜ (mem_insert_of_mem s (mem_image_of_mem _ hm))
    exact hh.subset fun _ hx => ⟨hx.1.1,fun hn => hn hx.2⟩

end Analytic

/-- A free ultrafilter disjoint from the generated ideal admits countably many
small envelopes covering the given analytic AD family, member by member.
Smallness here is in the ultrafilter dual, not in the original ideal. -/
theorem analytic_countable_envelopes (ha : ADFamily A) (h : AnalyticSet (adCodes A))
    {U : SetIdeal ℕ} (hu : U.IsUltrafilterDual) (he : PcfProject.Ideal.Le (generatedIdeal A) U) :
    ∃ C : Set (Set ℕ), C.Countable ∧ (∀ c ∈ C, U.Small (· ∈ c)) ∧
      ∀ a ∈ A, ∃ c ∈ C, a ⊆ c := by
  classical
  obtain ⟨X,_,_,f,hf,hr⟩ := analyticSet_iff_exists_polishSpace_range.mp h
  have hfam (x : X) : {n | f x n = true} ∈ A := by
    change f x ∈ adCodes A
    rw [← hr]
    exact mem_range_self _
  have had (x y : X) (hxy : f x ≠ f y) :
      {n | f x n = true ∧ f y n = true}.Finite := by
    apply ha.2 _ (hfam x) _ (hfam y)
    intro e
    apply hxy
    funext n
    have heq : f x n = true ↔ f y n = true := Set.ext_iff.mp e n
    exact Bool.eq_iff_iff.mpr heq
  obtain ⟨C,hc,hs,hmem⟩ := Analytic.polish_enveloped hu
    (fun _ hs => he _ (inIdeal_of_finite A hs)) f hf
    (fun x => he _ (inIdeal_of_mem (hfam x))) had
  refine ⟨C,hc,hs,?_⟩
  intro a hm
  let z : ℕ → Bool := fun n => decide (n ∈ a)
  have hz : {n | z n = true} = a := by ext n; simp [z]
  have hz' : z ∈ adCodes A := by
    change {n | z n = true} ∈ A
    rwa [hz]
  obtain ⟨x,hx⟩ := (show z ∈ range f from hr.symm ▸ hz')
  obtain ⟨c,hc',hc''⟩ := hmem x (mem_univ _)
  change {n | f x n = true} ⊆ c at hc''
  rw [hx,hz] at hc''
  exact ⟨c,hc',hc''⟩

/-- Local Mathias theorem: every positive set has an infinite subset
orthogonal to the entire analytic AD family. -/
theorem analytic_nowhereMAD (ha : ADFamily A) (h : AnalyticSet (adCodes A)) :
    NowhereMAD A := by
  refine ⟨ha,fun s hs => ?_⟩
  obtain ⟨U,hu,he,hU⟩ := (SetIdeal.positive_iff_ultra (generatedIdeal A) s).mp hs
  obtain ⟨C,hc,hsmall,hcov⟩ := analytic_countable_envelopes ha h hu he
  obtain ⟨t,ht,hi,ho⟩ := Analytic.escape hu
    (fun _ hf => he _ (inIdeal_of_finite A hf)) hU hc hsmall
  refine ⟨t,ht,hi,?_⟩
  intro a hm
  obtain ⟨c,hc',hac⟩ := hcov a hm
  exact (ho c hc').subset (fun _ hn => ⟨hn.1,hac hn.2⟩)

theorem analytic_frechet (ha : ADFamily A) (h : AnalyticSet (adCodes A)) :
    SetIdeal.Frechet (generatedIdeal A) :=
  (nowhereMAD_iff_frechet ha).mp (analytic_nowhereMAD ha h)

/-- Mathias's theorem. The repository convention requires an infinite family for MAD. -/
theorem not_mad_of_analytic (h : AnalyticSet (adCodes A)) : ¬ MAD A :=
  fun hm => nowhereMAD_not_MAD hm.1 (analytic_nowhereMAD hm.1.2 h) hm

theorem not_mad_of_borel (h : MeasurableSet (adCodes A)) : ¬ MAD A := by
  haveI : PolishSpace (ℕ → Bool) := polish_cantor
  exact not_mad_of_analytic h.analyticSet

end InfinitaryCombinatorics.MADTheory
