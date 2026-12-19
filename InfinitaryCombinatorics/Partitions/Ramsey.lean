import InfinitaryCombinatorics.Partitions.PairPartition
import InfinitaryCombinatorics.Filters.Duality
import Mathlib.Data.Fintype.Basic

/-! Infinite Ramsey for pairs from a free ultrafilter. Only finitely many
neighbourhoods are intersected at each step. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u v
variable {V : Type u} {K : Type v}

theorem ultra_finite_color [Finite K] {J : SetIdeal V}
    (hu : J.IsUltrafilterDual) (c : V → K) : ∃ k, J.Eventually (fun x => c x = k) := by
  classical
  letI := Fintype.ofFinite K
  obtain ⟨k, _, hk⟩ := hu.exists_eventually_of_finset_cover
    (P := fun k x => c x = k) Finset.univ
    (J.eventually_of_forall (fun x => ⟨c x, Finset.mem_univ _, rfl⟩))
  exact ⟨k, hk⟩

theorem ramsey_pairs [Infinite V] [Finite K] (c : PairColoring V K) :
    ∃ s : Set V, s.Infinite ∧ ∃ k, c.Monochromatic s k := by
  classical
  obtain ⟨J, hu, hfin⟩ := PcfProject.exists_ultrafilterDual_ideal_extending
    (PcfProject.Ideal.finiteSet V) PcfProject.Ideal.finiteSet_isProper
  choose d hd using fun x => ultra_finite_color hu (c.color x)
  obtain ⟨k, hk⟩ := ultra_finite_color hu d
  let r : V → V → Prop := fun x y => x ≠ y ∧ c.color x y = k
  haveI : Std.Symm r := ⟨fun x y h => ⟨h.1.symm, (c.symm y x).trans h.2⟩⟩
  have step (s : Finset V) (hs : ∀ x ∈ s, d x = k) :
      ∃ y, d y = k ∧ ∀ x ∈ s, r x y := by
    have he : J.Eventually (fun y => ∀ x ∈ s, r x y) := by
      induction s using Finset.induction_on with
      | empty => exact J.eventually_of_forall (by simp)
      | @insert a s ha ih =>
        have hn : J.Eventually (fun y => a ≠ y) := by
          apply hfin
          apply (finite_singleton a).subset
          intro y hy
          exact mem_singleton_iff.mpr (Classical.byContradiction hy).symm
        have ht := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
        apply J.eventually_mono (J.eventually_and (J.eventually_and hn (hd a)) ht)
        intro y h x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨h.1.1, h.1.2.trans (hs _ (Finset.mem_insert_self _ _))⟩
        · exact h.2 x hm
    exact ((SetIdeal.dual_neBot_iff J).mpr hu.1).nonempty_of_mem
      (s := {y | d y = k ∧ ∀ x ∈ s, r x y}) (J.eventually_and hk he)
  obtain ⟨f, _, hf⟩ := exists_seq_of_forall_finset_exists' (fun x => d x = k) r step
  have inj : Function.Injective f := fun _ _ h => by
    by_contra hn
    exact (hf hn).1 h
  refine ⟨range f, infinite_range_of_injective inj, k, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ h
  exact (hf (fun he => h (congrArg f he))).2

theorem pairPartition_aleph0 (V : Type u) (K : Type v) [Infinite V] [Finite K] :
    PairPartition V K ℵ₀ := by
  intro c
  obtain ⟨s, hs, k, hk⟩ := ramsey_pairs c
  obtain ⟨t, ht, he⟩ := le_mk_iff_exists_subset.mp (aleph0_le_mk_iff.mpr hs.to_subtype)
  exact ⟨t, k, he, hk.mono ht⟩

end InfinitaryCombinatorics
