import InfinitaryCombinatorics.MAD.UltraIntersection
import InfinitaryCombinatorics.MAD.Bookkeeping

/-!
# Chains inside a fixed free ultrafilter

Guzmán–Hrušák–Rodrigues–Todorčević–Tomita, arXiv:2004.08760, §3,
simple P-continuum points. An arbitrary ultrafilter first yields only an
*internally* unbounded decreasing chain. At a regular continuum a chain
generating the whole filter characterizes 𝔭(U) = 𝔠.
-/

namespace InfinitaryCombinatorics.FreeUltra
open Set Cardinal Filter Invariants MADTheory

variable {p : FreeUltra} {κ : Cardinal.{0}}

theorem strict_member {b : Set ℕ} (hb : b ∈ p.val) :
    ∃ y ∈ p.val, y ⊆ b ∧ ¬ AlmostSubset b y := by
  obtain ⟨s,_,hs⟩ := R0.splitting_univ b (infinite (p := p) hb)
  by_cases h : s ∈ p.val
  · exact ⟨b ∩ s,inter_mem hb h,inter_subset_left,
      fun he => hs.2 (he.trans (almostSubset_of_subset inter_subset_right))⟩
  refine ⟨b ∩ sᶜ,inter_mem hb (Ultrafilter.compl_mem_iff_notMem.mpr h),
    inter_subset_left,fun he => ?_⟩
  exact hs.1 (he.subset fun _ hx => ⟨hx.1,fun hm => hm.2 hx.2⟩)

/-- Strict decreasing refinement. Each step is internal, including at limit stages. -/
theorem decreasing_refinement {q : κ.ord.ToType → Set ℕ} (hk : κ ≤ p.pseudoNumber)
    (hq : ∀ i, q i ∈ p.val) :
    ∃ f : κ.ord.ToType → Set ℕ, TowerChain f ∧ ∀ i, f i ∈ p.val ∧ f i ⊆ q i := by
  classical
  let I := κ.ord.ToType
  let V := {b : Set ℕ // b ∈ p.val}
  have pick (i : I) (v : Iio i → V) :
      ∃ y : V, y.val ⊆ q i ∧ ∀ j, AlmostSubset y.val (v j).val ∧ ¬ AlmostSubset (v j).val y.val := by
    have hi : #(Iio i) < κ :=
      (mk_Iio_lt i (by rw [mk_ord_toType,Ordinal.type_toType])).trans_eq (mk_ord_toType _)
    obtain ⟨b,hb,hsub⟩ := p.bounds_of_index (f := fun j => (v j).val)
      (fun j => (v j).property) (hi.trans_le hk)
    obtain ⟨y,hy,hyb,hny⟩ := strict_member (p := p) hb
    refine ⟨⟨y ∩ q i,inter_mem hy (hq i)⟩,inter_subset_right,fun j => ⟨?_,?_⟩⟩
    · exact (almostSubset_of_subset (inter_subset_left.trans hyb)).trans (hsub j)
    exact fun h => hny ((hsub j).trans (h.trans (almostSubset_of_subset inter_subset_left)))
  let g : I → V := wellFounded_lt.fix fun i v =>
    (pick i (fun j => v j.val j.property)).choose
  have step (i : I) : (g i).val ⊆ q i ∧ ∀ j : Iio i,
      AlmostSubset (g i).val (g j.val).val ∧ ¬ AlmostSubset (g j.val).val (g i).val := by
    have he : g i = (pick i (fun j => g j.val)).choose := WellFounded.fix_eq _ _ _
    rw [he]
    exact (pick i (fun j => g j.val)).choose_spec
  exact ⟨fun i => (g i).val,⟨fun i => infinite (p := p) (g i).property,
    fun i j h => (step j).2 ⟨i,h⟩⟩,fun i => ⟨(g i).property,(step i).1⟩⟩

theorem unbounded_chain (p : FreeUltra) :
    ∃ f : p.pseudoNumber.ord.ToType → Set ℕ, TowerChain f ∧ p.Unbounded (range f) := by
  obtain ⟨F,hF,he⟩ := p.pseudoNumber_attained
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType p.pseudoNumber).trans he.symm)
  obtain ⟨f,ht,hq⟩ := decreasing_refinement (p := p) (q := fun i => (e i).val)
    (le_refl _) (fun i => hF.1 _ (e i).property)
  refine ⟨f,ht,forall_mem_range.mpr (fun i => (hq i).1),?_⟩
  rintro ⟨b,hb,hs⟩
  refine hF.2 ⟨b,hb,fun a ha => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
  have h := (hs _ (mem_range_self i)).trans (almostSubset_of_subset (hq i).2)
  simpa only [hi] using h

/-- A generating chain on the initial ordinal of λ. -/
def ChainBase (p : FreeUltra) (κ : Cardinal.{0}) : Prop :=
  ∃ f : κ.ord.ToType → Set ℕ, TowerChain f ∧ (∀ i, f i ∈ p.val) ∧
    ∀ a ∈ p.val, ∃ i, AlmostSubset (f i) a

theorem chainBase_lower (h : p.ChainBase κ) : κ.ord.cof ≤ p.pseudoNumber := by
  obtain ⟨f,ht,hm,hsub⟩ := h
  obtain ⟨F,hF,he⟩ := p.pseudoNumber_attained
  choose g hg using fun a : F => hsub a.val (hF.1 _ a.property)
  have hco : IsCofinal (range g) := by
    intro i
    by_contra hn
    refine hF.2 ⟨f i,hm i,fun a ha => ?_⟩
    have hi : g ⟨a,ha⟩ < i := lt_of_not_ge fun he' => hn ⟨_,mem_range_self _,he'⟩
    exact (ht.2 _ _ hi).1.trans (hg ⟨a,ha⟩)
  rw [← Ordinal.cof_toType]
  exact (Order.cof_le hco).trans (mk_range_le.trans he.le)

theorem simple_iff (p : FreeUltra) :
    p.pseudoNumber = 𝔠 ↔ (𝔠 : Cardinal.{0}).IsRegular ∧ p.ChainBase 𝔠 := by
  constructor
  · intro h
    have hr := p.pseudoNumber_regular
    rw [h] at hr
    let V := {b : Set ℕ | b ∈ p.val}
    haveI : Nonempty V := ⟨⟨Set.univ,univ_mem⟩⟩
    have hv : #V ≤ 𝔠 := by
      simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le V
    obtain ⟨q,hq⟩ := continuum_schedule V hv
    obtain ⟨f,ht,hh⟩ := decreasing_refinement (p := p) (q := fun i => (q i).val)
      h.ge (fun i => (q i).property)
    refine ⟨hr,f,ht,fun i => (hh i).1,fun a ha => ?_⟩
    obtain ⟨i,hi⟩ := hq ⟨a,ha⟩
    exact ⟨i,almostSubset_of_subset (by simpa only [hi] using (hh i).2)⟩
  · rintro ⟨hr,hb⟩
    exact le_antisymm p.pseudoNumber_le_continuum (hr.cof_ord.ge.trans (chainBase_lower hb))

end InfinitaryCombinatorics.FreeUltra
