import InfinitaryCombinatorics.PCF.SpectralBatches
import InfinitaryCombinatorics.PCF.SpectralMinimalCut
import InfinitaryCombinatorics.PCF.PpWidthStability

/-!
# The upper spectrum at a singular cut

At countable cofinality the tables absorb even a list of length μ.
All size comparisons on collections of spectral cardinals use explicit
lifts. No regularity, interval shape or final segment property of the
spectrum is assumed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ τ : Cardinal.{u}}

/-- A spectral list of length at most μ can be divided into test
batches along any sequence tending cofinally to μ. -/
theorem spectral_batches_of_size {E : Set Cardinal.{u}} (he : #E ≤ lift.{u+1} μ)
    (κ : ℕ → Cardinal.{u}) (hl : ∀ n, κ n < μ)
    (hc : ∀ ν < μ, ∃ n, ν < κ n) :
    ∃ D : ℕ → Set Cardinal.{u}, (∀ n, #(D n) ≤ lift.{u+1} (κ n)) ∧
      ∀ ν ∈ E, ∃ n, ν ∈ D n := by
  classical
  have hcard : Nonempty (E ↪ Point μ) := by
    rw [← lift_mk_le',show #(Point μ) = μ from mk_ord_toType _,lift_id'.{u,u+1}]
    exact he
  obtain ⟨f⟩ := hcard
  let g := Function.extend f (fun x : E => x.val) (fun _ => 0)
  let p (n) (i : Point (κ n)) : Point μ :=
    Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm i).val,
      lt_trans (show (Ordinal.ToType.mk.symm i).val < (κ n).ord from
        (Ordinal.ToType.mk.symm i).property) (ord_lt_ord.mpr (hl n))⟩
  refine ⟨fun n => range (g ∘ p n),?_,?_⟩
  · intro n
    have h := mk_range_le_lift (f := g ∘ p n)
    rw [lift_id'.{u,u+1},show #(Point (κ n)) = κ n from mk_ord_toType _] at h
    exact h
  intro ν hν
  let i := f ⟨ν,hν⟩
  obtain ⟨n,hn⟩ := hc _ (lt_ord.mp (show (Ordinal.ToType.mk.symm i).val < μ.ord from (Ordinal.ToType.mk.symm i).property))
  let t : Point (κ n) := Ordinal.ToType.mk ⟨_,lt_ord.mpr hn⟩
  have ht : p n t = i := by
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    simp only [p,t,OrderIso.symm_apply_apply]
  refine ⟨n,t,?_⟩
  simp only [Function.comp_apply,ht,g,i,f.injective.extend_apply]

/-- A global system at a countable-cofinality singular cut with only
the *upper* spectrum bounded by μ. -/
theorem HasSpectralSystem.of_singular_boundary (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hm : μ.IsSingular) (hcf : μ.ord.cof = ℵ₀)
    (hi : #I < μ)
    (hs : ∀ ν < μ, HasSpectralSystem (fun i : {i // a i < ν} => a i.val))
    (hc : #{τ // Possible a τ ∧ μ ≤ τ} ≤ lift.{u+1} μ) :
    HasSpectralSystem a := by
  obtain ⟨A,b,hA,hb,_⟩ := singular_factors hm
  haveI : Countable A := mk_le_aleph0_iff.mp (hA.trans hcf).le
  haveI : Nonempty A := mk_ne_zero_iff.mp ((hA.trans hcf).trans_ne aleph0_ne_zero)
  obtain ⟨e,onto⟩ := exists_surjective_nat A
  let κ (n) := max (max ℵ₁ #I) (b (e n))
  have hu : ℵ₁ < μ := by
    rw [← succ_aleph0]
    exact hm.isSuccLimit.succ_lt (hcf.ge.trans_lt hm.cof_ord_lt)
  have hl (n) : κ n < μ := max_lt (max_lt hu hi) (hb.below _)
  have cof (ν) (hν : ν < μ) : ∃ n, ν < κ n := by
    obtain ⟨i,h⟩ := hb.tend _ hν
    obtain ⟨n,rfl⟩ := onto i
    exact ⟨n,(h _ le_rfl).trans_le (le_max_right _ _)⟩
  obtain ⟨D,hd,cover⟩ := spectral_batches_of_size
    (E := {τ | Possible a τ ∧ μ ≤ τ}) hc κ hl cof
  let γ (n) := Order.succ (Order.succ (κ n))
  have bound (n) : γ n < μ := hm.isSuccLimit.succ_lt (hm.isSuccLimit.succ_lt (hl n))
  refine spectral_of_batches (μ := μ) hr hp (fun n => {i | a i < γ n})
    (fun n => hs _ (bound n)) κ (fun n => (le_max_left _ _).trans (le_max_left _ _))
    (fun n => (le_max_right _ _).trans (le_max_left _ _)) ?_ ?_ D hd
    (fun ν hν h => cover ν ⟨hν,h⟩)
  · exact fun n i h => Order.succ_le_iff.mp (le_of_not_gt h)
  intro ν hν
  obtain ⟨n,hn⟩ := cof _ hν
  exact ⟨n,hn.le⟩

/-- At a countable-cofinality singular cut, pass to the actual
generator of the witnessing product before counting the upper labels. -/
theorem spectralIdeal_large_above (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hm : μ.IsSingular) (hcf : μ.ord.cof = ℵ₀)
    (hi : #I < μ) {U : Ideal I} (hu : U.IsUltrafilterDual) (he : Ideal.Le (spectralIdeal hr hp) U)
    (hc : HasTrueCofinality (frame a U) (length τ))
    (hs : ∀ ξ < μ, (spectralIdeal hr hp).Small (· ∈ {i | a i < ξ})) {S : Set I} (hS : ¬ U.Small (· ∈ S)) :
    lift.{u+1} μ < #{ν // OnSupport a S ν ∧ μ ≤ ν ∧ ν ≤ τ} := by
  by_contra! h
  obtain ⟨T,hT⟩ := progressive_generator hr hp (show Possible a τ from by
    obtain ⟨ν,hν,hc'⟩ := ultra_tcf_indexed hr hu
    obtain rfl := unique_tcf _ hc hc'
    exact ⟨hν,_,hu,hc⟩)
  let W := S ∩ T
  have hw : ¬ U.Small (· ∈ W) := by
    apply mt (hu.small_iff_not_eventually _).mp
    exact not_not.mpr (U.eventually_and ((hu.small_or_compl_small _).resolve_left hS)
      ((hu.small_or_compl_small _).resolve_left (ultra_generator hr hp hT hu hc)))
  apply hw
  apply he
  apply HasSpectralSystem.of_singular_boundary (a := fun i : W => a i.val)
    (fun i => hr i.val) (fun i => (mk_set_le W).trans_lt (hp i.val)) hm hcf
    ((mk_set_le W).trans_lt hi)
  · intro ξ hξ
    let B := {i : W | a i.val < ξ}
    have good : HasSpectralSystem (fun i : {i // a i < ξ} => a i.val) := hs _ hξ
    exact good.comap (fun i => hr i.val) (fun i : B => ⟨i.val.val,i.property⟩)
      (fun i => ((mk_set_le B).trans (mk_set_le W)).trans_lt (hp i.val.val))
  apply le_trans (mk_subtype_mono ?_) h
  rintro ν ⟨hν,hle⟩
  have hv := (possible_restrict_iff hr W).mp hν
  exact ⟨hv.mono inter_subset_left,hle,
    Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp hT.small _ (hv.mono inter_subset_right))⟩

/-- When the first bad cut has countable cofinality, its actual
witnessing tcf crosses the entire μ-sized index jump. -/
theorem spectralIdeal_jump (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hm : μ.IsSingular) (hcf : μ.ord.cof = ℵ₀)
    (ha : ℵ_ μ.ord = μ) (hi : #I < μ) {U : Ideal I}
    (hu : U.IsUltrafilterDual) (he : Ideal.Le (spectralIdeal hr hp) U)
    (hc : HasTrueCofinality (frame a U) (length τ)) (ht : μ ≤ τ)
    (hs : ∀ ξ < μ, (spectralIdeal hr hp).Small (· ∈ {i | a i < ξ})) :
    ℵ_ (μ.ord + (Order.succ μ).ord) ≤ τ := by
  by_contra! h
  obtain ⟨l,hlist⟩ := interval_list_of_short_jump hm.aleph0_le (ha.le.trans ht) h
  have many := spectralIdeal_large_above hr hp hm hcf hi hu he hc hs (S := univ) hu.isProper
  have le := mk_range_le_lift (f := l)
  rw [lift_id'.{u,u+1},show #(Point μ) = μ from mk_ord_toType _] at le
  apply many.not_ge
  apply le_trans (mk_subtype_mono (q := fun ν => ν ∈ range l) ?_) le
  exact fun ν hν => hlist ν (ha.le.trans hν.2.1) hν.2.2

end InfinitaryCombinatorics.PCF
