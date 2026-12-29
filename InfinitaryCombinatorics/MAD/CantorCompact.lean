import InfinitaryCombinatorics.MAD.CantorDecisions
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Sequences

/-!
# From binary decisions to compact spaces

Convergent subsequences are indexed by strictly increasing maps whose
ranges are positive. Compactness supplies a cluster point. The binary
decisions on a countable basis then force the full positive restriction
to converge to that point.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set Filter Topology TopologicalSpace Forcing

variable {J : SetIdeal ℕ}

theorem cantorConvergesOn_range_iff {c : ℕ → Sacks.Space} {e : ℕ → ℕ}
    (he : StrictMono e) {x : Sacks.Space} :
    CantorConvergesOn c (range e) x ↔ Tendsto (c ∘ e) atTop (𝓝 x) := by
  rw [cantorConvergesOn_iff_bits,tendsto_pi_nhds]
  constructor
  · intro h i
    obtain ⟨m,hm⟩ := (h i).bddAbove
    apply tendsto_nhds_of_eventually_eq
    exact (he.tendsto_atTop.eventually (eventually_gt_atTop m)).mono fun n hn => by
      by_contra bad
      exact hn.not_ge (hm ⟨mem_range_self n,bad⟩)
  intro h i
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((h i).eventually
    ((isOpen_discrete ({x i} : Set Bool)).eventually_mem (mem_singleton _)))
  apply ((finite_Iio m).image e).subset
  rintro _ ⟨⟨n,rfl⟩,hne⟩
  exact ⟨n,lt_of_not_ge (fun l => hne (hm n l)),rfl⟩

/-- This also works for compact second-countable spaces without a
chosen metric or a separation axiom. -/
theorem CantorFinBW.compact_subsequence (h : CantorFinBW J) (hj : Admissible J)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    (u : ℕ → X) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ Positive J (range e) ∧ ∃ x, Tendsto (u ∘ e) atTop (𝓝 x) := by
  obtain ⟨B,hB,_,hb⟩ := exists_countable_basis X
  obtain ⟨V,hV⟩ := (hB.insert univ).exists_eq_range (insert_nonempty _ _)
  obtain ⟨R,hR,hd⟩ := cantorFinBW_iff_decisions.mp h (fun i => u ⁻¹' V i)
  have hi : R.Infinite := fun fin => hR (hj.finite_small fin)
  let e := Nat.nth (· ∈ R)
  have he : StrictMono e := Nat.nth_strictMono (p := (· ∈ R)) hi
  have er : range e = R := Nat.range_nth_of_infinite (p := (· ∈ R)) hi
  obtain ⟨x,g,hg,ht⟩ := CompactSpace.tendsto_subseq (u ∘ e)
  refine ⟨e,he,er.symm ▸ hR,x,tendsto_def.mpr ?_⟩
  intro U hU
  obtain ⟨W,hw,hx,sub⟩ := hb.mem_nhds_iff.mp hU
  obtain ⟨i,rfl⟩ : W ∈ range V := hV ▸ mem_insert_of_mem _ hw
  have large : (R ∩ u ⁻¹' V i).Infinite := by
    intro small
    obtain ⟨m,hm⟩ := small.bddAbove
    obtain ⟨n,hn,hn'⟩ := ((ht.eventually ((hb.isOpen hw).eventually_mem hx)).and
      ((he.comp hg).tendsto_atTop.eventually (eventually_gt_atTop m))).exists
    exact hn'.not_ge (hm ⟨er ▸ mem_range_self (g n),hn⟩)
  obtain ⟨m,hm⟩ := ((hd i).resolve_right large).bddAbove
  apply (he.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
  intro n hn
  apply sub
  by_contra bad
  exact hn.not_ge (hm ⟨er ▸ mem_range_self n,bad⟩)

end InfinitaryCombinatorics.SetIdeal
