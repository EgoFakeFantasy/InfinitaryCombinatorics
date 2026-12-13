import InfinitaryCombinatorics.Forcing.CohenNames
import InfinitaryCombinatorics.Forcing.GoodLimit

/-! Goodness for arbitrary Cohen products. Decisions of a fixed name
only depend on the finite trace of a condition on a countable support. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Cohen

variable {I X : Type} {D : ℕ → Type}

theorem supported_name {v : ∀ n, D n → Completion (Poset I)} (hv : PartitionName v) :
    ∃ s : Set I, s.Countable ∧ ∀ n a, Supported s (v n a) := by
  haveI (n : ℕ) : Countable {a : D n // v n a ≠ ⊥} := by
    have size : #{a | v n a ≠ ⊥} < ℵ₁ :=
      (ccc I).indexed (v := fun a : {a | v n a ≠ ⊥} => v n a.val) (fun a => a.property)
        (fun a b ne => hv.2 n a.val b.val (fun e => ne (Subtype.ext e)))
    exact mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp size)
  obtain ⟨s,c,h⟩ := countable_support
    (fun t : Σ n, {a : D n // v n a ≠ ⊥} => v t.1 t.2.val)
  refine ⟨s,c,fun n a => ?_⟩
  by_cases nz : v n a = ⊥
  · exact fun p hp => False.elim (hp ((congrArg (cone p ⊓ ·) nz).trans (inf_bot_eq _)))
  exact h ⟨n,a,nz⟩

theorem rows_good (I : Type) (T : ℕ → X → ∀ n, D n → Prop) :
    RowsGood T ℵ₁ (Completion (Poset I)) := by
  intro v hv
  obtain ⟨s,c,h⟩ := supported_name hv
  let W := s ×ˢ (univ : Set ℕ)
  let tr (p : Poset I) := (graph p : Set (I × ℕ)) ∩ W
  have count : (range tr).Countable := by
    refine (countable_setOf_finite_subset (c.prod (countable_univ (α := ℕ)))).mono ?_
    rintro _ ⟨p,rfl⟩
    exact ⟨(graph p).finite_toSet.subset inter_subset_left,inter_subset_right⟩
  choose rep eq using fun t : range tr => t.property
  choose f possible using fun (t : range tr) (n : ℕ) => hv.possible (cone_pos (rep t)) n
  haveI : Nonempty (range tr) := (range_nonempty _).to_subtype
  refine GoodAt.iff_cover.mpr ⟨range f,range_nonempty _,
    mk_range_le.trans_lt (lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr count)),?_⟩
  intro x hx
  obtain ⟨k,hk⟩ := positive_join (v := fun k => ⨅ n, event (v n) (T k x n)) hx
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ hk
  let t : range tr := ⟨tr p,mem_range_self p⟩
  refine ⟨_,mem_range_self (f := f) t,k,fun n => ?_⟩
  obtain ⟨q,sub,dec,⟨r,rp,rq⟩⟩ := h n _ _ (possible t n)
  have cmp : Compatible p q := by
    apply compatible
    intro i a b ha hb
    have mem : (i,a) ∈ tr (rep t) := by
      rw [eq t]
      exact ⟨ha,sub (mem_support.mpr ⟨_,hb⟩),mem_univ _⟩
    exact assigns r i a b (stronger.mp rp mem.1) (stronger.mp rq hb)
  have pos : cone p ⊓ v n (f t n) ≠ ⊥ := fun z => cone_compat.mpr cmp
    (bot_unique ((inf_le_inf_left _ dec).trans_eq z))
  exact event_of_compatible hv pos (l.trans (iInf_le _ n))

end Cohen

end InfinitaryCombinatorics.Forcing
