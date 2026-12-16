import InfinitaryCombinatorics.PCF.StrongSpectrum
import InfinitaryCombinatorics.PCF.GeneratorCompactness

/-!
# Spectrum size and canonical generators under SSH

Shelah, *Advances in Cardinal Arithmetic*, Sh:420, Claim 6.2(1):
(A) implies (B) implies (C). We count distinct labels, including in the
complete spectra. The initial segments themselves work as generators
at every regular label, and this property characterizes SSH.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} {a : I → Cardinal.{u}} {μ σ τ : Cardinal.{u}}

theorem FactorLimit.infinite (h : FactorLimit a μ) : (range a).Infinite := by
  intro hf
  obtain ⟨i,_,hi⟩ := h.2 0 h.1
  obtain ⟨ξ,hξ⟩ := (hf.inter_of_left (Iio μ)).exists_maximalFor id _ ⟨a i,mem_range_self _,hi⟩
  obtain ⟨j,hj,hj'⟩ := h.2 ξ hξ.1.2
  exact hj.not_ge (hξ.le (show a j ∈ range a ∩ Iio μ from ⟨mem_range_self _,hj'⟩))

/-- The cut at a strict limit is recovered from the least factor at or
above it, adding one common endpoint if no such factor exists. -/
theorem factorLimit_card_le (a : I → Cardinal.{u}) :
    #{μ // FactorLimit a μ} ≤ #(range a) := by
  by_cases hf : (range a).Finite
  · have he : {μ | FactorLimit a μ} = ∅ :=
      eq_empty_of_forall_notMem fun _ hm => (show FactorLimit a _ from hm).infinite hf
    rw [show {μ // FactorLimit a μ} = ↥{μ | FactorLimit a μ} from rfl,he]
    simp
  have hi := aleph0_le_mk_iff.mpr (infinite_coe_iff.mpr hf)
  let E := insert (⨆ i, a i) (range a)
  have hu (x : {μ // FactorLimit a μ}) : (E ∩ Ici x.val).Nonempty := by
    refine ⟨_,mem_insert _ _,?_⟩
    change x.val ≤ ⨆ i, a i
    by_contra! hn
    obtain ⟨i,hi',_⟩ := x.property.2 _ hn
    exact hi'.not_ge (le_ciSup bddAbove_of_small i)
  choose f hmem hmin using fun x => Cardinal.lt_wf.has_min _ (hu x)
  let g (x) : E := ⟨f x,(hmem x).1⟩
  have hg : StrictMono g := by
    intro x y hxy
    obtain ⟨i,hx,hy⟩ := y.property.2 x.val hxy
    have hle := le_of_not_gt (hmin x (a i) ⟨mem_insert_of_mem _ (mem_range_self _),hx.le⟩)
    exact (hle.trans_lt hy).trans_le (hmem y).2
  exact (mk_le_of_injective hg.injective).trans (mk_insert_le.trans_eq (add_one_eq hi))

/-- Claim 6.2(1), (B) to (C). In fact no regular point is approached
from below. If the cutoff is small then the intersection is empty. -/
theorem spectrum_bounded_of_card (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hc : #{ν // Possible a ν} ≤ #(range a)) (ht : τ.IsRegular) :
    sSup {ν | Possible a ν ∧ ν < τ} < τ := by
  refine sSup_lt_of_lt_cof_ord (s := {ν | Possible a ν ∧ ν < τ}) ?_ (fun _ h => h.2)
  rw [ht.lift.cof_ord]
  by_cases h : #I < τ
  · have he := mk_range_le_lift (f := a)
    rw [lift_id'.{u,u+1}] at he
    exact (mk_le_mk_of_subset (show {ν | Possible a ν ∧ ν < τ} ⊆ {ν | Possible a ν} from
      fun _ hn => hn.1)).trans_lt (hc.trans_lt (he.trans_lt (Cardinal.lift_lt.mpr h)))
  have he : {ν | Possible a ν ∧ ν < τ} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ν ⟨hn,hν⟩
    obtain ⟨i,hi⟩ := hn.lower hr
    exact h (((hp i).trans_le hi).trans hν)
  rw [he]
  simpa using (Cardinal.IsRegular.lift.{u+1} ht).pos

namespace ShelahStrong

variable (h : ShelahStrong.{u})
include h

/-- Claim 6.2(1), (A) to (B), with no injectivity requirement. -/
theorem spectrum_card (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    #{ν // Possible a ν} = #(range a) := by
  change #({ν | Possible a ν} : Set _) = #(range a)
  refine le_antisymm ?_ (mk_le_mk_of_subset ?_)
  · by_cases hf : (range a).Finite
    · apply mk_le_mk_of_subset
      intro ν hn
      rcases (h.possible_iff hr hp).mp hn with hv | ⟨μ,hm,_⟩
      · exact hv
      exact False.elim (hm.infinite hf)
    let f (x : {μ // FactorLimit a μ}) := Order.succ x.val
    have hsub : {ν | Possible a ν} ⊆ range a ∪ range f := by
      intro ν hn
      rcases (h.possible_iff hr hp).mp hn with hv | ⟨μ,hm,rfl⟩
      · exact .inl hv
      exact .inr ⟨⟨μ,hm⟩,rfl⟩
    exact (mk_le_mk_of_subset hsub).trans ((mk_union_le _ _).trans
      ((add_le_add le_rfl (mk_range_le.trans (factorLimit_card_le a))).trans_eq
        (add_eq_self (aleph0_le_mk_iff.mpr (infinite_coe_iff.mpr hf)))))
  rintro _ ⟨i,rfl⟩
  exact possible_coordinate a hr i

theorem complete_card (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (σ : Cardinal.{u}) : #{ν // CompletePossible a σ ν} = #(range a) := by
  change #({ν | CompletePossible a σ ν} : Set _) = #(range a)
  refine le_antisymm ((mk_le_mk_of_subset (show {ν | CompletePossible a σ ν} ⊆
      {ν | Possible a ν} from fun ν hn => CompletePossible.possible hn hr)).trans_eq
    (h.spectrum_card hr hp)) (mk_le_mk_of_subset ?_)
  rintro _ ⟨i,rfl⟩
  exact (CompleteOn.coordinate hr (mem_univ i)).completePossible

theorem spectrum_bounded (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (ht : τ.IsRegular) : sSup {ν | Possible a ν ∧ ν < τ} < τ :=
  spectrum_bounded_of_card hr hp (h.spectrum_card hr hp).le ht

/-- The weak threshold at any *regular* cardinal is just a pointwise test.
At a singular cutoff use `threshold_eq_bounded` instead. -/
theorem threshold_at_regular (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (ht : τ.IsRegular) (S : Set I) :
    (belowIdeal a (Order.succ τ)).Small (· ∈ S) ↔ ∀ i ∈ S, a i ≤ τ := by
  rw [below_iff_onSupport hr]
  refine ⟨fun hf i hi => Order.lt_succ_iff.mp
    (hf _ (subset_pcfClosure hr S hi)),fun hs ν hn => ?_⟩
  have hR (i : S) := hr i.val
  have hP (i : S) := (mk_set_le S).trans_lt (hp i.val)
  have hw := (possible_restrict_iff hr S).mpr hn
  rw [Order.lt_succ_iff]
  rcases (h.possible_iff hR hP).mp hw with ⟨i,rfl⟩ | ⟨μ,hm,rfl⟩
  · exact hs i.val i.property
  have hm' : μ ≤ τ := by
    by_contra! hlt
    obtain ⟨i,hi,_⟩ := hm.2 _ hlt
    exact hi.not_ge (hs i.val i.property)
  exact Order.succ_le_iff.mpr (hm'.lt_of_ne (fun he =>
    (hm.singular hR hP).cof_ord_lt.ne (he ▸ ht.cof_ord)))

theorem initial_generates (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (ht : τ.IsRegular) : Generates a τ {i | a i ≤ τ} := by
  obtain ⟨B,hg⟩ := closed_generators_for hr hp (fun _ : PUnit.{u+1} => τ)
  have hv := (hg PUnit.unit).1
  apply hv.replace
  · exact (belowIdeal a _).subset_small (belowIdeal a _).empty_small
      (fun _ hi => hi.2 (hv.le hr hi.1))
  exact (h.threshold_at_regular hr hp ht _).mpr fun _ hi => hi

/-- One canonical, closed and nested choice at *all* regular labels,
with arbitrary repetitions and no smallness condition on their index. -/
theorem initial_system {X : Type v} (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) {b : X → Cardinal.{u}} (hb : ∀ x, (b x).IsRegular) :
    SpectralSystem a b (fun x => {i | a i ≤ b x}) := by
  have gen (x) := h.initial_generates hr hp (hb x)
  have hle (x) (ν) (hv : OnSupport a {i | a i ≤ b x} ν) : ν ≤ b x :=
    Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp (gen x).small _ hv)
  exact ⟨gen,fun x => Subset.antisymm (fun i hi => hle x _ hi) (subset_pcfClosure hr _),
    fun x _ hv i hi => le_trans hi (hle x _ hv)⟩

/-- The ordinary spectrum of each initial segment is the initial
segment of the ordinary spectrum, and likewise at every completeness. -/
theorem complete_initial_iff (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (ht : τ.IsRegular) (S : Set I) :
    CompleteOn a (S ∩ {i | a i ≤ τ}) σ μ ↔ CompleteOn a S σ μ ∧ μ ≤ τ := by
  constructor
  · intro hw
    exact ⟨hw.mono inter_subset_left,Order.lt_succ_iff.mp
      ((below_iff_onSupport hr).mp (h.initial_generates hr hp ht).small _
        ((hw.mono inter_subset_right).onSupport hr))⟩
  rintro ⟨⟨hm,J,hj,hc,he,hT⟩,hle⟩
  have hk := (h.initial_generates hr hp hm).eventually_of_tcf hr hp hm hT
  exact ⟨hm,J,hj,hc,J.eventually_and he
    (J.eventually_mono hk (fun _ hi => le_trans hi hle)),hT⟩

end ShelahStrong

/-- It suffices to have the initial-generator law on progressive
sequences. There is no assumption about the cardinality of the spectrum. -/
theorem shelahStrong_iff_initial_generators :
    ShelahStrong.{u} ↔ ∀ (X : Type u) (b : X → Cardinal.{u}) (ν : Cardinal.{u}),
      (∀ i, (b i).IsRegular) → (∀ i, #X < b i) → ν.IsRegular →
        Generates b ν {i | b i ≤ ν} := by
  refine ⟨fun h _ _ _ => h.initial_generates,fun h μ hm => ?_⟩
  refine le_antisymm (csSup_le' (s := {τ | Represented μ μ.ord.cof τ}) ?_)
    (ppAt_bounds hm le_rfl).1
  rintro τ ⟨ht,S,c,K,_,_,ha,hp,hk,_,hc⟩
  have hg := h _ c _ ha.regular hp (isRegular_succ hm.aleph0_le)
  have ho : CompleteOn c {i | c i ≤ Order.succ μ} ℵ₀ τ :=
    ⟨ht,K,hk,complete_aleph0 K,K.subset_small K.empty_small
      (fun i hi => hi ((ha.below i).le.trans (Order.le_succ _))),hc⟩
  exact Order.lt_succ_iff.mp ((below_iff_onSupport ha.regular).mp hg.small _
    (ho.onSupport ha.regular))

end InfinitaryCombinatorics.PCF
