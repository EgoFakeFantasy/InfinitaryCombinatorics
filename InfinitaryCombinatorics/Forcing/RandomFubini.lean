import InfinitaryCombinatorics.Forcing.RandomSupport

/-! For a Boolean subset name, infinitude is almost sure infinitude of
its measurable reading. An independent random row hits each of its
tails in each color by Fubini, even though the subset itself may be new. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon
open scoped ENNReal

variable {I : Type}

open Filter

abbrev Bits := ℕ → Bool

theorem reading_infinite {v : ℕ → Algebra I} (hv : InfiniteName v)
    {f : Sample I → Bits} (mf : Measurable f)
    (eq : ∀ n, value (prob I) {x | f x n = true} = v n) :
    ∀ᵐ x ∂prob I, {n | f x n = true}.Infinite := by
  have tail (k : ℕ) : ∀ᵐ x ∂prob I, ∃ n ≥ k, f x n = true := by
    let a (n : ℕ) := {x | f x n = true}
    have m (n) : MeasurableSet (a n) := by
      have h : Measurable (fun x => f x n) := (measurable_pi_apply n).comp mf
      exact h (measurableSet_singleton true)
    let U := ⋃ n : Set.Ici k, a n
    have meas : MeasurableSet U := MeasurableSet.iUnion fun n : Set.Ici k => m n
    have top : value (prob I) U = ⊤ := by
      unfold U
      rw [value_union (fun n : Set.Ici k => m n)]
      exact top_unique ((hv k).ge.trans (iSup_le fun n => iSup_le fun hn =>
        le_iSup_of_le (⟨n,hn⟩ : Set.Ici k) (eq n).ge))
    have null : prob I Uᶜ = 0 := by
      rw [← value_bot meas.compl,value_compl meas,top,compl_top]
    filter_upwards [mem_ae_iff.mpr null] with x hx
    obtain ⟨n,h⟩ := mem_iUnion.mp hx
    exact ⟨n,n.property,h⟩
  filter_upwards [ae_all_iff.mpr tail] with x hx
  intro fin
  obtain ⟨k,hk⟩ := fin.bddAbove
  obtain ⟨n,hn,e⟩ := hx (k+1)
  exact Nat.not_succ_le_self _ (hn.trans (hk e))

def hit (k : ℕ) (b : Bool) : Set (Bits × Bits) :=
  ⋃ n : Set.Ici k, {z | z.1 n = true} ∩ Prod.snd ⁻¹' bit b n

theorem hit_meas (k b) : MeasurableSet (hit k b) := by
  refine MeasurableSet.iUnion fun n : Set.Ici k => MeasurableSet.inter ?_
    (measurable_snd (bit_meas b n))
  have h : Measurable (fun z : Bits × Bits => z.1 n) :=
    (measurable_pi_apply _).comp measurable_fst
  exact h (measurableSet_singleton true)

/-- Use a fresh coordinate to avoid almost surely null sections. -/
theorem independent_null {f : Sample I → Bits} (mf : Measurable f)
    {i : I} (ind : IndepFun f (fun x => x i) (prob I))
    {U : Set (Bits × Bits)} (m : MeasurableSet U)
    (small : ∀ᵐ x ∂prob I, law (Prod.mk (f x) ⁻¹' U) = 0) :
    prob I ((fun x => (f x,x i)) ⁻¹' U) = 0 := by
  have mi : Measurable (fun x : Sample I => x i) := measurable_pi_apply _
  have row : (prob I).map (fun x => x i) = law :=
    Measure.infinitePi_map_eval (fun _ => law) i
  rw [← Measure.map_apply (mf.prodMk mi) m,
    ind.map_prod_eq_prod_map_map mf.aemeasurable mi.aemeasurable,row]
  apply Measure.measure_prod_null_of_ae_null m
  change ∀ᵐ y ∂(prob I).map f, law (Prod.mk y ⁻¹' U) = 0
  have meas : Measurable (fun y => law (Prod.mk y ⁻¹' U)) :=
    measurable_measure_prodMk_left m
  apply (ae_map_iff mf.aemeasurable (meas (measurableSet_singleton 0))).mpr
  exact small

theorem miss_null {f : Sample I → Bits} (mf : Measurable f)
    (inf : ∀ᵐ x ∂prob I, {n | f x n = true}.Infinite)
    {i : I} (ind : IndepFun f (fun x => x i) (prob I)) (k : ℕ) (b : Bool) :
    prob I ((fun x => (f x,x i)) ⁻¹' (hit k b)ᶜ) = 0 := by
  apply independent_null mf ind (hit_meas k b).compl
  filter_upwards [inf] with x hx
  refine measure_mono_null ?_ (constant_null (hx.diff (finite_lt_nat k)) (!b))
  intro y hy n hn
  have ne : y (Nat.pair 0 n) ≠ b := fun e =>
    hy (mem_iUnion.mpr ⟨⟨n,Nat.le_of_not_gt hn.2⟩,hn.1,e⟩)
  cases b
  · exact Bool.eq_true_of_not_eq_false ne
  exact Bool.eq_false_of_not_eq_true ne

end Random.Product

end InfinitaryCombinatorics.Forcing
