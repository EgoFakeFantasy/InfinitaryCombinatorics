import Mathlib.Topology.Sequences
import InfinitaryCombinatorics.MAD.ConvEscape
import InfinitaryCombinatorics.MAD.SacksNewReal
import InfinitaryCombinatorics.MAD.SacksTraceKB

/-!
# Convergent rational rows and the Sacks trace

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, §4.3,
the comparison after Definition 41. The branch space and the infinitely
often trace are the actual Sacks objects. An extension of a finite word
is chosen only as an auxiliary topological point.
-/

namespace InfinitaryCombinatorics.MADTheory.Conv

open Set Filter Topology Cardinal SetIdeal Forcing Forcing.Sacks
open scoped Forcing

noncomputable def extWord (w : List Bool) : Space := by
  classical
  exact if h : ∃ y : Space, PiNat.res y w.length = w then h.choose else fun _ => false

theorem extWord_res (x : Space) (n : ℕ) :
    PiNat.res (extWord (PiNat.res x n)) n = PiNat.res x n := by
  have h : ∃ y : Space, PiNat.res y (PiNat.res x n).length = PiNat.res x n :=
    ⟨x,by rw [PiNat.res_length]⟩
  rw [extWord,dif_pos h]
  simpa only [PiNat.res_length] using h.choose_spec

theorem extWord_tendsto (x : Space) :
    Tendsto (fun n => extWord (PiNat.res x n)) atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun k => tendsto_const_nhds.congr' ?_
  exact (eventually_gt_atTop k).mono fun n h =>
    (PiNat.res_eq_res.mp (extWord_res x n) h).symm

/-- All approximants lie strictly above their requested centres, so
every cofinal subsequence with a fixed centre has infinite range. -/
theorem rightApprox :
    ∃ q : Ico (0 : ℝ) 1 → ℕ → Point,
      (∀ x n, x.val < val (q x n)) ∧
      (∀ x n, val (q x n) < x.val + 1 / ((n : ℝ) + 1)) := by
  have ex (x : Ico (0 : ℝ) 1) (n : ℕ) :
      ∃ p : Point, x.val < val p ∧ val p < x.val + 1 / ((n : ℝ) + 1) := by
    have hp : 0 < 1 / ((n : ℝ) + 1) :=
      one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (lt_min x.property.2 (lt_add_of_pos_right x.val hp))
    obtain ⟨h,l⟩ := lt_min_iff.mp ha'
    exact ⟨⟨a,x.property.1.trans ha.le,h.le⟩,ha,l⟩
  choose q h l using ex
  exact ⟨q,h,l⟩

theorem rationalLabels {z : Space → Ico (0 : ℝ) 1}
    (hc : Continuous (fun x => (z x).val)) :
    ∃ u : List Bool → Point, ∀ x : Space,
      Tendsto (fun n => val (u (PiNat.res x n))) atTop (𝓝 (z x).val) := by
  obtain ⟨q,h,l⟩ := rightApprox
  refine ⟨fun w => q (z (extWord w)) w.length,fun x => ?_⟩
  have hz := (hc.tendsto x).comp (extWord_tendsto x)
  have hup := hz.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hz hup (fun n => (h _ _).le) ?_
  intro n
  simp only [Function.comp_apply,PiNat.res_length]
  exact (l _ _).le

theorem toTrace : Katetov ideal Sacks.trace := by
  classical
  obtain ⟨a,ha,hb⟩ := exists_between (zero_lt_one : (0 : ℝ) < 1)
  have hu : ¬ (Icc (0 : ℝ) a).Countable := by
    rw [← le_aleph0_iff_set_countable,mk_Icc_real ha]
    exact aleph0_lt_continuum.not_ge
  obtain ⟨f,m,c,i⟩ := isClosed_Icc.exists_nat_bool_injection_of_not_countable hu
  let z (x : Space) : Ico (0 : ℝ) 1 :=
    ⟨f x,(m (mem_range_self x)).1,(m (mem_range_self x)).2.trans_lt hb⟩
  obtain ⟨u,h⟩ := rationalLabels (z := z) c
  refine ⟨u,fun s hs => trace_small.mpr ?_⟩
  obtain ⟨F,hF,sp⟩ := sparse_of_small hs
  apply ((hF.countable.union (countable_range val)).preimage i).mono
  intro x hx
  change f x ∈ F ∪ range val
  by_contra hn
  have fx : f x ∉ F := fun a => hn (Or.inl a)
  obtain ⟨U,hU,hfinite⟩ := sp _ fx
  have outside : f x ∈ (val '' (s ∩ val ⁻¹' U))ᶜ := by
    rintro ⟨q,_,eq⟩
    exact hn (Or.inr ⟨q,eq⟩)
  have hv := inter_mem hU ((hfinite.image val).isClosed.isOpen_compl.mem_nhds outside)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((h x).eventually (show
    ∀ᶠ y in 𝓝 (f x), y ∈ U ∩ (val '' (s ∩ val ⁻¹' U))ᶜ from hv))
  obtain ⟨n,l,mem⟩ := hx N
  exact (hN n l).2 (mem_image_of_mem _ ⟨mem,(hN n l).1⟩)

/-- Apply the library's injectivization on the original binary tree.
The transport through ℕ affects neither list lengths nor the ideal conv. -/
theorem injection :
    ∃ g : List Bool → Point, Function.Injective g ∧
      ∀ s : Set Point, ideal.Small (· ∈ s) → Sacks.trace.Small (· ∈ g ⁻¹' s) := by
  classical
  haveI : Infinite Point := by
    refine ⟨fun hf => ?_⟩
    letI := hf
    exact admissible.1 (inIdeal_of_finite rows (finite_univ : (univ : Set Point).Finite))
  letI : Encodable Point := Encodable.ofCountable Point
  letI : Denumerable Point := Denumerable.ofEncodableOfInfinite Point
  let e := Denumerable.eqv Point
  have hj : Admissible (ideal.pushforward e) :=
    ⟨admissible.1.pushforward e,fun _ =>
      inIdeal_of_finite rows ((finite_singleton _).preimage e.injective.injOn)⟩
  obtain ⟨u,hu⟩ := toTrace
  have red : Katetov (ideal.pushforward e) Sacks.trace :=
    ⟨e ∘ u,fun a h => hu (e ⁻¹' a) h⟩
  obtain ⟨v,hv,hm⟩ := (trace_iff_injective hj).mp red
  refine ⟨e.symm ∘ v,e.symm.injective.comp hv,fun s hs => hm (e.symm ⁻¹' s) ?_⟩
  change ideal.Small (fun p => e.symm (e p) ∈ s)
  apply ideal.subset_small hs
  intro p hp
  change e.symm (e p) ∈ s at hp
  rwa [Equiv.symm_apply_apply] at hp

theorem kb_trace : KatetovBlass ideal Sacks.trace := by
  obtain ⟨g,i,h⟩ := injection
  exact ⟨g,fun _ hs => hs.preimage i.injOn,h⟩

theorem of_sacks {A : Set (Set ℕ)} (ha : MAD A)
    (pres : ∀ v : ℕ → Sacks.Algebra, InfiniteName v →
      (⨅ a : A, finiteOn v a.val) = ⊥) :
    ¬ Katetov (generatedIdeal A) ideal :=
  fun h => (mad_iff_trace ha).mp pres (h.trans toTrace)

end InfinitaryCombinatorics.MADTheory.Conv
