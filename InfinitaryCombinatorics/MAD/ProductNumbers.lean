import InfinitaryCombinatorics.MAD.ProductRows
import InfinitaryCombinatorics.MAD.SplittingProducts
import InfinitaryCombinatorics.MAD.PositiveDiagonal
import Mathlib.Topology.Compactness.CountablyCompact

/-!
# The first product size at which sequential compactness fails

The indices and every factor belong to Type 0. The minimum is used only
when a failing product exists. For both first-countable Hausdorff classes
the Boolean power at the splitting number supplies such a product.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Filter Topology TopologicalSpace Invariants

section Countable

private theorem thin_seqCompact {X : Type} [TopologicalSpace X] [SeqCompactSpace X]
    (u : ℕ → X) {s : Set ℕ} (hs : s.Infinite) :
    ∃ t ⊆ s, t.Infinite ∧ ∃ x, ∀ V ∈ 𝓝 x, AlmostSubset t (u ⁻¹' V) := by
  let e (n : ℕ) := (hs.natEmbedding s n).val
  have inj : Function.Injective e := Subtype.val_injective.comp (hs.natEmbedding s).injective
  obtain ⟨x,g,hg,lim⟩ := SeqCompactSpace.tendsto_subseq (u ∘ e)
  refine ⟨range (e ∘ g),range_subset_iff.mpr (fun n => (hs.natEmbedding s (g n)).property),
    infinite_range_of_injective (inj.comp hg.injective),x,fun V hv => ?_⟩
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp (tendsto_def.mp lim V hv)
  apply ((finite_Iio m).image (e ∘ g)).subset
  rintro _ ⟨⟨n,rfl⟩,bad⟩
  exact ⟨n,lt_of_not_ge (fun le => bad (hm n le)),rfl⟩

/-- Thin once for each coordinate, then take an infinite pseudointersection
of the resulting decreasing sequence of index sets. -/
theorem seqCompactSpace_countable_pi {ι : Type} [Countable ι] (X : ι → Type)
    [∀ i, TopologicalSpace (X i)] [∀ i, SeqCompactSpace (X i)] :
    SeqCompactSpace (∀ i, X i) := by
  classical
  constructor
  intro u _
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨u 0,mem_univ _,id,strictMono_id,tendsto_pi_nhds.mpr fun i => isEmptyElim i⟩
  obtain ⟨q,onto⟩ := exists_surjective_nat ι
  let Y := {s : Set ℕ // s.Infinite}
  let v (i : ι) (n : ℕ) := u n i
  have step (n : ℕ) (s : Y) : ∃ t : Y, t.val ⊆ s.val ∧
      ∃ x, ∀ V ∈ 𝓝 x, AlmostSubset t.val (v (q n) ⁻¹' V) := by
    obtain ⟨t,sub,inf,lim⟩ := thin_seqCompact (v (q n)) s.property
    exact ⟨⟨t,inf⟩,sub,lim⟩
  choose next sub lim using step
  let A : ℕ → Y := Nat.rec ⟨Set.univ,infinite_univ⟩ next
  obtain ⟨b,inf,almost⟩ := diagonal_infinite (Q := fun n => (A n).val)
    (antitone_nat_of_succ_le (fun n => sub n (A n))) (fun n => (A n).property)
  have each (i : ι) : ∃ x, ∀ V ∈ 𝓝 x, AlmostSubset b (v i ⁻¹' V) := by
    obtain ⟨n,rfl⟩ := onto i
    obtain ⟨x,hx⟩ := lim n (A n)
    exact ⟨x,fun V hv => (almost (n+1)).trans (hx V hv)⟩
  choose x conv using each
  let e := Nat.nth (· ∈ b)
  have he : StrictMono e := Nat.nth_strictMono (p := (· ∈ b)) inf
  have er : range e = b := Nat.range_nth_of_infinite (p := (· ∈ b)) inf
  refine ⟨x,mem_univ _,e,he,tendsto_pi_nhds.mpr fun i => tendsto_def.mpr ?_⟩
  intro V hv
  obtain ⟨m,hm⟩ := (conv i V hv).bddAbove
  apply (he.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
  intro n hn
  exact of_not_not fun miss => hn.not_ge (hm ⟨er ▸ mem_range_self n,miss⟩)

end Countable

section Minimum

/-- Failure for one specified family with its given topologies. -/
def FailingSeqProduct (P : ∀ X : Type, TopologicalSpace X → Prop)
    (ι : Type) (X : ι → Type) [t : ∀ i, TopologicalSpace (X i)] : Prop :=
  (∀ i, P (X i) (t i)) ∧ ¬ SeqCompactSpace (∀ i, X i)

/-- Cardinalities of index types witnessing failure for the class P. -/
def seqProductFailureSizes (P : ∀ X : Type, TopologicalSpace X → Prop) : Set Cardinal.{0} :=
  {ρ | ∃ (ι : Type) (X : ι → Type) (t : ∀ i, TopologicalSpace (X i)),
    #ι = ρ ∧ @FailingSeqProduct P ι X t}

noncomputable def seqCompactProductNumber (P : ∀ X : Type, TopologicalSpace X → Prop) :
    Cardinal.{0} := sInf (seqProductFailureSizes P)

variable {P : ∀ X : Type, TopologicalSpace X → Prop} {κ : Cardinal.{0}}

theorem seqCompactProductNumber_attained (ex : (seqProductFailureSizes P).Nonempty) :
    seqCompactProductNumber P ∈ seqProductFailureSizes P :=
  csInf_mem ex

theorem smallProductsSeqCompact_iff_le (ex : (seqProductFailureSizes P).Nonempty) :
    SmallProductsSeqCompact P κ ↔ κ ≤ seqCompactProductNumber P := by
  constructor
  · intro prod
    obtain ⟨ι,X,t,eq,good,bad⟩ := seqCompactProductNumber_attained ex
    exact le_of_not_gt fun lt => bad (@prod ι X t (eq.trans_lt lt) good)
  intro le ι X t small valid
  by_contra bad
  have mem : #ι ∈ seqProductFailureSizes P := ⟨ι,X,t,rfl,valid,bad⟩
  exact small.not_ge (le.trans (csInf_le' mem))

theorem splittingNumber_mem_seqProductFailureSizes (bool : P Bool inferInstance) :
    R0.splittingNumber ∈ seqProductFailureSizes P := by
  refine ⟨R0.splittingNumber.ord.ToType,fun _ => Bool,fun _ => inferInstance,
    mk_ord_toType _,fun _ => bool,?_⟩
  intro compact
  exact ((lt_splittingNumber_iff_seqCompactSpace_bool _).mpr compact).not_ge
    (mk_ord_toType R0.splittingNumber).ge

theorem seqCompactProductNumber_attained_of_bool (bool : P Bool inferInstance) :
    seqCompactProductNumber P ∈ seqProductFailureSizes P :=
  seqCompactProductNumber_attained ⟨_,splittingNumber_mem_seqProductFailureSizes bool⟩

theorem smallProductsSeqCompact_iff_le_of_bool (bool : P Bool inferInstance) :
    SmallProductsSeqCompact P κ ↔ κ ≤ seqCompactProductNumber P :=
  smallProductsSeqCompact_iff_le ⟨_,splittingNumber_mem_seqProductFailureSizes bool⟩

end Minimum

/-- The factor class defining σ. -/
def FirstCountableCountablyCompactT2 (X : Type) (t : TopologicalSpace X) : Prop :=
  @FirstCountableTopology X t ∧ @CountablyCompactSpace X t ∧ @T2Space X t

/-- The factor class defining σ_K. -/
def FirstCountableCompactT2 (X : Type) (t : TopologicalSpace X) : Prop :=
  @FirstCountableTopology X t ∧ @CompactSpace X t ∧ @T2Space X t

noncomputable def sigma : Cardinal.{0} := seqCompactProductNumber FirstCountableCountablyCompactT2
noncomputable def sigmaK : Cardinal.{0} := seqCompactProductNumber FirstCountableCompactT2

private theorem bool_sigma : FirstCountableCountablyCompactT2 Bool inferInstance :=
  ⟨inferInstance,inferInstance,inferInstance⟩

private theorem bool_sigmaK : FirstCountableCompactT2 Bool inferInstance :=
  ⟨inferInstance,inferInstance,inferInstance⟩

theorem sigma_attained : sigma ∈ seqProductFailureSizes FirstCountableCountablyCompactT2 :=
  seqCompactProductNumber_attained_of_bool bool_sigma

theorem sigmaK_attained : sigmaK ∈ seqProductFailureSizes FirstCountableCompactT2 :=
  seqCompactProductNumber_attained_of_bool bool_sigmaK

theorem smallProductsSeqCompact_iff_le_sigma {κ : Cardinal.{0}} :
    SmallProductsSeqCompact FirstCountableCountablyCompactT2 κ ↔ κ ≤ sigma :=
  smallProductsSeqCompact_iff_le_of_bool bool_sigma

theorem smallProductsSeqCompact_iff_le_sigmaK {κ : Cardinal.{0}} :
    SmallProductsSeqCompact FirstCountableCompactT2 κ ↔ κ ≤ sigmaK :=
  smallProductsSeqCompact_iff_le_of_bool bool_sigmaK

theorem sigma_bounds : ℵ₁ ≤ sigma ∧ sigma ≤ sigmaK ∧ sigmaK ≤ R0.splittingNumber := by
  refine ⟨smallProductsSeqCompact_iff_le_sigma.mp ?_,?_,
    csInf_le' (splittingNumber_mem_seqProductFailureSizes bool_sigmaK)⟩
  · intro ι X t small good
    let : Countable ι := Cardinal.mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp small)
    let : ∀ i, FirstCountableTopology (X i) := fun i => (good i).1
    let : ∀ i, CountablyCompactSpace (X i) := fun i => (good i).2.1
    let : ∀ i, SeqCompactSpace (X i) := fun _ => inferInstance
    exact seqCompactSpace_countable_pi X
  obtain ⟨ι,X,t,sz,good,bad⟩ := sigmaK_attained
  let : ∀ i, TopologicalSpace (X i) := t
  let : ∀ i, CompactSpace (X i) := fun i => (good i).2.1
  have mem : sigmaK ∈ seqProductFailureSizes FirstCountableCountablyCompactT2 :=
    ⟨ι,X,t,sz,fun i => ⟨(good i).1,inferInstance,(good i).2.2⟩,bad⟩
  exact csInf_le' mem

theorem sigma_eq_splittingNumber_iff_products :
    sigma = R0.splittingNumber ↔
      SmallProductsSeqCompact FirstCountableCountablyCompactT2 R0.splittingNumber := by
  rw [smallProductsSeqCompact_iff_le_sigma]
  exact ⟨fun h => h.ge,fun le => le_antisymm (sigma_bounds.2.1.trans sigma_bounds.2.2) le⟩

theorem sigma_eq_splittingNumber_iff_uniform_rows
    (gap : boundingNumber < R0.splittingNumber.ord.cof) :
    sigma = R0.splittingNumber ↔
      ∀ h : ℕ → ℕ, (∀ n, 0 < h n) → ∃ l : ℕ → ℕ, (∀ n, (n+1)^2 * h n ≤ l n) ∧
        SmallProductsWideRows FirstCountableCountablyCompactT2 R0.splittingNumber h l := by
  rw [sigma_eq_splittingNumber_iff_products]
  refine ⟨fun prod => prod.uniform_rows gap,fun rows => ?_⟩
  obtain ⟨l,_,hl⟩ := rows (fun _ => 1) (fun _ => Nat.zero_lt_one)
  exact hl.seqCompact

theorem sigma_eq_splittingNumber_iff_unit_rows
    (gap : boundingNumber < R0.splittingNumber.ord.cof) :
    sigma = R0.splittingNumber ↔ ∃ l : ℕ → ℕ,
      SmallProductsWideRows FirstCountableCountablyCompactT2 R0.splittingNumber (fun _ => 1) l :=
  sigma_eq_splittingNumber_iff_products.trans (small_products_seqCompact_iff_wide gap)

end InfinitaryCombinatorics.MADTheory
