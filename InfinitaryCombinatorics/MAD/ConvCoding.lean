import InfinitaryCombinatorics.MAD.ConvRows
import InfinitaryCombinatorics.Forcing.SacksFusion
import Mathlib.Topology.Sequences

/-!
# Coding Cantor sequences by distinct rational points

An increasing numerical code makes the rational labels injective, even
for sequences with repetitions. Convergence of any subsequence of labels
recovers convergence of the corresponding Cantor subsequence.
-/
namespace InfinitaryCombinatorics.MADTheory.Conv
open Set Filter Topology Cardinal Forcing

/-- An injective choice from a sequence of infinite subsets of a countable
space. The numerical code of each new label exceeds the preceding one. -/
theorem distinct_labels {X : Type*} [Countable X] (A : ℕ → Set X)
    (hA : ∀ n, (A n).Infinite) :
    ∃ f : ℕ → X, Function.Injective f ∧ ∀ n, f n ∈ A n := by
  obtain ⟨code,hi⟩ := Countable.exists_injective_nat X
  have step (n m : ℕ) : ∃ p ∈ A n, m < code p := by
    obtain ⟨_,⟨p,hp,rfl⟩,h⟩ := ((hA n).image hi.injOn).exists_gt m
    exact ⟨p,hp,h⟩
  choose g hg hgt using step
  let f : ℕ → X := Nat.rec (g 0 0) (fun n p => g (n+1) (code p))
  have inc : StrictMono (code ∘ f) := strictMono_nat_of_lt_succ fun n => hgt _ _
  exact ⟨f,fun _ _ e => inc.injective (congrArg code e),fun n => by cases n <;> exact hg _ _⟩

/-- Injective rational approximations inside the unit interval. -/
theorem approximate_injective {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Ioo (0 : ℝ) 1) :
    ∃ f : ℕ → Point, Function.Injective f ∧
      ∀ n, u n < val (f n) ∧ val (f n) < u n + 1 / ((n : ℝ) + 1) := by
  let b (n : ℕ) := min 1 (u n + 1 / ((n : ℝ) + 1))
  have hb (n) : u n < b n := lt_min (hu n).2 (lt_add_of_pos_right _ (by positivity))
  choose q hq _ hval using fun n => row (hu n).1 (hb n) (min_le_left _ _)
  obtain ⟨f,hi,hf⟩ := distinct_labels (fun i => range (q i)) hq
  refine ⟨f,hi,fun n => ?_⟩
  obtain ⟨i,he⟩ := hf n
  rw [← he]
  exact ⟨(hval n i).1,(hval n i).2.trans_le (min_le_right _ _)⟩

/-- A single injective labelling works simultaneously for all increasing
subsequences. Its real-valued limit need not be rational. -/
theorem code_sequence (c : ℕ → Sacks.Space) :
    ∃ f : ℕ → Point, Function.Injective f ∧
      ∀ e : ℕ → ℕ, StrictMono e → ∀ y : ℝ, Tendsto (val ∘ f ∘ e) atTop (𝓝 y) →
        ∃ x, Tendsto (c ∘ e) atTop (𝓝 x) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  have hu : ¬ (Icc a b).Countable := by
    rw [← le_aleph0_iff_set_countable,mk_Icc_real hb]
    exact aleph0_lt_continuum.not_ge
  obtain ⟨z,hz,hc,hi⟩ := isClosed_Icc.exists_nat_bool_injection_of_not_countable hu
  have hmem (n) : z (c n) ∈ Ioo (0 : ℝ) 1 :=
    ⟨ha.trans_le (hz (mem_range_self _)).1,(hz (mem_range_self _)).2.trans_lt hb'⟩
  obtain ⟨f,hf,hq⟩ := approximate_injective (u := z ∘ c) hmem
  refine ⟨f,hf,fun e he y hy => ?_⟩
  have lo := hy.sub ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp he.tendsto_atTop)
  rw [sub_zero] at lo
  have ht : Tendsto (z ∘ (c ∘ e)) atTop (𝓝 y) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le lo hy
      (fun n => sub_le_iff_le_add.mpr (hq (e n)).2.le) (fun n => (hq (e n)).1.le)
  have emb := hc.isClosedEmbedding hi
  obtain ⟨x,rfl⟩ := emb.isClosed_range.mem_of_tendsto ht
    (Eventually.of_forall (fun _ => mem_range_self _))
  exact ⟨x,emb.isEmbedding.tendsto_nhds_iff.mpr ht⟩

/-- An injective sequence chosen from a convergent row still tends
to its limit, regardless of the order of the chosen points. -/
theorem tendsto_of_range_subset {u v : ℕ → Point} {x : ℝ}
    (hu : Tendsto (val ∘ u) atTop (𝓝 x)) (hv : Function.Injective v)
    (sub : range v ⊆ range u) : Tendsto (val ∘ v) atTop (𝓝 x) := by
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hu.eventually (show ∀ᶠ y in 𝓝 x, y ∈ U from hU))
  obtain ⟨k,hk⟩ := (((finite_Iio m).image u).preimage hv.injOn).bddAbove
  apply (eventually_gt_atTop k).mono
  intro n hn
  obtain ⟨i,hi⟩ := sub (mem_range_self n)
  have hmn : m ≤ i := le_of_not_gt fun l => hn.not_ge (hk ⟨i,l,hi⟩)
  change val (v n) ∈ U
  rw [← hi]
  exact hm i hmn

end InfinitaryCombinatorics.MADTheory.Conv
