import InfinitaryCombinatorics.MAD.SimultaneousProducts
import InfinitaryCombinatorics.MAD.SplitCofinality
import InfinitaryCombinatorics.Invariants.Splitting
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Bases

/-!
# The splitting threshold for products of second-countable compact spaces

An infinite set unsplit by the preimages of all basic open sets gives
one common subsequence. Compactness provides a limit in each coordinate.
Conversely, a splitting family obstructs convergence in a power of Bool.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Filter Topology TopologicalSpace

private theorem countable_open_tests (X : Type) [TopologicalSpace X]
    [SecondCountableTopology X] :
    ∃ V : ℕ → Set X, ∀ x : X, ∀ U ∈ 𝓝 x,
      ∃ k, IsOpen (V k) ∧ x ∈ V k ∧ V k ⊆ U := by
  obtain ⟨B,hB,_,basis⟩ := exists_countable_basis X
  obtain ⟨V,cover⟩ := Set.countable_iff_exists_subset_range.mp hB
  refine ⟨V,fun x U hu => ?_⟩
  obtain ⟨W,hw,hx,sub⟩ := basis.mem_nhds_iff.mp hu
  obtain ⟨k,rfl⟩ := cover hw
  exact ⟨k,basis.isOpen hw,hx,sub⟩

/-- Once the indices decide every basic open set, a subsequential limit
is a limit along the entire increasing enumeration of those indices. -/
private theorem converges_of_unsplit_tests {X : Type} [TopologicalSpace X]
    [CompactSpace X] [SecondCountableTopology X] (v : ℕ → X) (V : ℕ → Set X)
    (basis : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ k, IsOpen (V k) ∧ x ∈ V k ∧ V k ⊆ U)
    {e : ℕ → ℕ} (he : StrictMono e)
    (free : ∀ k, ¬ R0.Splits (v ⁻¹' V k) (range e)) :
    ∃ x, Tendsto (v ∘ e) atTop (𝓝 x) := by
  obtain ⟨x,g,hg,lim⟩ := CompactSpace.tendsto_subseq (v ∘ e)
  refine ⟨x,tendsto_def.mpr ?_⟩
  intro U hu
  obtain ⟨k,op,hx,sub⟩ := basis x U hu
  have hit : (range e ∩ v ⁻¹' V k).Infinite := by
    intro fin
    obtain ⟨m,hm⟩ := fin.bddAbove
    obtain ⟨n,hn,late⟩ := ((lim.eventually (op.eventually_mem hx)).and
      ((he.comp hg).tendsto_atTop.eventually (eventually_gt_atTop m))).exists
    exact late.not_ge (hm ⟨mem_range_self (g n),hn⟩)
  have fin : (range e \ v ⁻¹' V k).Finite :=
    not_infinite.mp fun h => free k ⟨hit,h⟩
  obtain ⟨m,hm⟩ := fin.bddAbove
  apply (he.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
  intro n hn
  apply sub
  by_contra bad
  exact hn.not_ge (hm ⟨mem_range_self n,bad⟩)

/-- The compact factors need only be second countable. -/
theorem seqCompactSpace_pi_of_lt_splittingNumber {ι : Type} (X : ι → Type)
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, SecondCountableTopology (X i)] (small : #ι < R0.splittingNumber) :
    SeqCompactSpace (∀ i, X i) := by
  classical
  constructor
  intro u _
  choose V basis using fun i => countable_open_tests (X i)
  let test (p : ι × ℕ) := {n : ℕ | u n p.1 ∈ V p.1 p.2}
  have few : #(range test) < R0.splittingNumber := by
    apply mk_range_le.trans_lt
    rw [mk_prod,lift_id,lift_id,mk_nat]
    exact Cardinal.mul_lt_of_lt aleph0_lt_splittingNumber.le small aleph0_lt_splittingNumber
  obtain ⟨R,_,inf,free⟩ := thin_tests infinite_univ few
  let e := Nat.nth (· ∈ R)
  have he : StrictMono e := Nat.nth_strictMono (p := (· ∈ R)) inf
  have er : range e = R := Nat.range_nth_of_infinite (p := (· ∈ R)) inf
  have each (i : ι) : ∃ x : X i, Tendsto (fun n => u (e n) i) atTop (𝓝 x) := by
    apply converges_of_unsplit_tests (fun n => u n i) (V i) (basis i) he
    intro k
    rw [er]
    exact free _ (mem_range_self (i,k))
  choose x lim using each
  exact ⟨x,mem_univ _,e,he,tendsto_pi_nhds.mpr lim⟩

/-- Each coordinate of a converging Boolean subsequence is eventually
constant. A splitting family coded by the coordinates rules this out. -/
theorem lt_splittingNumber_iff_seqCompactSpace_bool (ι : Type) :
    #ι < R0.splittingNumber ↔ SeqCompactSpace (ι → Bool) := by
  constructor
  · exact fun h => seqCompactSpace_pi_of_lt_splittingNumber (fun _ : ι => Bool) h
  classical
  intro compact
  let : SeqCompactSpace (ι → Bool) := compact
  by_contra! le
  obtain ⟨S,hs,sz⟩ := R0.exists_minimal_splitting
  obtain ⟨j⟩ := (show Nonempty (S ↪ ι) from sz.le.trans le)
  let B : ι → Set ℕ := Function.extend j Subtype.val (fun _ => ∅)
  let u (n : ℕ) (i : ι) := decide (n ∈ B i)
  obtain ⟨x,e,he,lim⟩ := SeqCompactSpace.tendsto_subseq u
  obtain ⟨a,ha,inside,outside⟩ := hs (range e) (infinite_range_of_injective he.injective)
  let i := j ⟨a,ha⟩
  have eq : B i = a := j.injective.extend_apply _ _ _
  have bit (n : ℕ) : u n i = true ↔ n ∈ a := by simp [u,eq]
  have err : {n ∈ range e | u n i ≠ x i}.Finite := by
    obtain ⟨m,hm⟩ := eventually_atTop.mp ((tendsto_pi_nhds.mp lim i).eventually
      ((isOpen_discrete ({x i} : Set Bool)).eventually_mem (mem_singleton _)))
    apply ((finite_Iio m).image e).subset
    rintro _ ⟨⟨n,rfl⟩,bad⟩
    exact ⟨n,lt_of_not_ge (fun l => bad (hm n l)),rfl⟩
  by_cases hx : x i = true
  · exact outside (err.subset fun n hn => ⟨hn.1,fun h => hn.2 ((bit n).mp (h.trans hx))⟩)
  exact inside (err.subset fun n hn => ⟨hn.1,fun h => hx (h.symm.trans ((bit n).mpr hn.2))⟩)

theorem smallProductsSeqCompact_splittingNumber :
    SmallProductsSeqCompact
      (fun X t => @CompactSpace X t ∧ @SecondCountableTopology X t)
      R0.splittingNumber := by
  intro ι X t small valid
  let : ∀ i, CompactSpace (X i) := fun i => (valid i).1
  let : ∀ i, SecondCountableTopology (X i) := fun i => (valid i).2
  exact seqCompactSpace_pi_of_lt_splittingNumber X small

/-- The Boolean example makes the product bound sharp for the whole class. -/
theorem smallProductsSeqCompact_compact_secondCountable_iff (κ : Cardinal.{0}) :
    SmallProductsSeqCompact
      (fun X t => @CompactSpace X t ∧ @SecondCountableTopology X t) κ ↔
      κ ≤ R0.splittingNumber := by
  constructor
  · intro prod
    by_contra! high
    have sc : SeqCompactSpace (R0.splittingNumber.ord.ToType → Bool) :=
      prod R0.splittingNumber.ord.ToType (fun _ => Bool)
        ((mk_ord_toType R0.splittingNumber).trans_lt high) (fun _ => ⟨inferInstance,inferInstance⟩)
    exact ((lt_splittingNumber_iff_seqCompactSpace_bool _).mpr sc).not_ge
      (mk_ord_toType R0.splittingNumber).ge
  intro le ι X t small valid
  exact smallProductsSeqCompact_splittingNumber ι X (small.trans_le le) valid

end InfinitaryCombinatorics.MADTheory
