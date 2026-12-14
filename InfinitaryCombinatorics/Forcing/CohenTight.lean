import InfinitaryCombinatorics.Forcing.IdealNames
import InfinitaryCombinatorics.Forcing.CohenGood

/-! Preservation of tight MAD families in arbitrary Cohen products.
All possible-point sets of a sequence of names are read from a countable
collection of finite traces. A single ground ideal member works below
the original Boolean condition. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

open MADTheory
namespace Cohen

variable {I : Type} {A : Set (Set ℕ)}

/-- The set of possible points depends only on a finite trace. -/
theorem countable_possibilities (v : ℕ → Completion (Poset I)) :
    (range (fun p : Poset I => possiblePoints v (cone p))).Countable := by
  classical
  obtain ⟨s,c,h⟩ := countable_support v
  let W := s ×ˢ (univ : Set ℕ)
  let tr (p : Poset I) := (graph p : Set (I × ℕ)) ∩ W
  have count : (range tr).Countable := by
    refine (countable_setOf_finite_subset (c.prod (countable_univ (α := ℕ)))).mono ?_
    rintro _ ⟨p,rfl⟩
    exact ⟨(graph p).finite_toSet.subset inter_subset_left,inter_subset_right⟩
  have mono (p q) (le : tr q ⊆ tr p) :
      possiblePoints v (cone p) ⊆ possiblePoints v (cone q) := by
    intro n hn
    obtain ⟨t,sub,l,r,rp,rt⟩ := h n p hn
    have cmp : Compatible q t := by
      apply compatible
      intro i a b ha hb
      have mem := le (show (i,a) ∈ tr q from
        ⟨ha,sub (mem_support.mpr ⟨_,hb⟩),mem_univ _⟩)
      exact assigns r i a b (stronger.mp rp mem.1) (stronger.mp rt hb)
    exact fun z => cone_compat.mpr cmp (bot_unique ((inf_le_inf_left _ l).trans_eq z))
  choose rep eq using fun t : range tr => t.property
  letI : Countable (range tr) := count.to_subtype
  refine (countable_range (fun t => possiblePoints v (cone (rep t)))).mono ?_
  rintro _ ⟨p,rfl⟩
  let t : range tr := ⟨tr p,mem_range_self p⟩
  exact ⟨t,Subset.antisymm (mono _ _ (eq t).ge) (mono _ _ (eq t).le)⟩

theorem preserves_tight (h : Tight A) (v : ℕ → ℕ → Completion (Poset I))
    {p : Completion (Poset I)} (pos : p ≠ ⊥) (hv : ∀ j, PositiveBelow A p (v j)) :
    ∃ b, InIdeal A b ∧ ∀ j, p ≤ meetValue (v j) b := by
  let T := ⋃ j, range (fun q : Poset I => possiblePoints (v j) (cone q))
  have cnt : T.Countable := countable_iUnion fun j => countable_possibilities _
  let S := {s ∈ T | ¬ InIdeal A s}
  have mem (j) (q : Poset I) (l : cone q ≤ p) :
      possiblePoints (v j) (cone q) ∈ S :=
    ⟨mem_iUnion.mpr ⟨j,mem_range_self q⟩,(hv j).possible (cone_pos q) l⟩
  obtain ⟨_,⟨r,rfl⟩,lr⟩ := cone_dense.2 _ pos
  obtain ⟨f,sur⟩ := (cnt.mono (show S ⊆ T from fun _ hs => hs.1)).exists_eq_range
    ⟨_,mem 0 r lr⟩
  obtain ⟨b,small,hits⟩ := h.2 f (fun j => (show f j ∈ S from sur.symm ▸ mem_range_self j).2)
  refine ⟨b,small,fun j => le_iInf fun k => ?_⟩
  refine (le_compl_iff_disjoint_right.mpr
    (disjoint_iff.mpr (cone_dense.detect ?_))).trans_eq (compl_compl _)
  rintro _ ⟨q,rfl⟩ l
  have m := mem j q (l.trans inf_le_left)
  rw [sur] at m
  obtain ⟨i,hi⟩ := m
  have inf := hits i
  rw [hi] at inf
  obtain ⟨n,⟨nz,hb⟩,kn⟩ := infinite_tail_point inf k
  have u : v j n ≤ ⨆ m ≥ k, (v j ⊓ checkSubset _ b) m :=
    le_iSup_of_le n (le_iSup_of_le kn (le_inf le_rfl (by simp [checkSubset,hb])))
  exact nz (bot_unique ((inf_le_inf (l.trans inf_le_right) u).trans compl_inf_eq_bot.le))

theorem preserves_mad (h : Tight A) {v : ℕ → Completion (Poset I)} (hv : InfiniteName v) :
    (⨅ a : A, finiteOn v a.val) = ⊥ := by
  by_contra nz
  let p := ⨅ a : A, finiteOn v a.val
  have miss (a) (ha : a ∈ A) : p ≤ finiteOn v a := iInf_le _ (⟨a,ha⟩ : A)
  obtain ⟨b,small,le⟩ := preserves_tight h (fun _ => v) nz
    (fun _ => hv.positive_of_orthogonal miss)
  have bound := finiteOn_ideal small miss
  rw [finiteOn_eq] at bound
  exact nz (bot_unique ((le_inf (le 0) bound).trans inf_compl_eq_bot.le))

end Cohen

end InfinitaryCombinatorics.Forcing
