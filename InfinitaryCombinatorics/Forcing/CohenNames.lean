import InfinitaryCombinatorics.Forcing.Cohen
import InfinitaryCombinatorics.Forcing.Reading

/-! Canonical Cohen names and the support of countable lists of Boolean
values. Every condition compatible with a supported event stays compatible
when we assign a fresh coordinate off that support. -/

namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Cohen

variable {I : Type u}

noncomputable def value (i : I) (a : ℕ) : Completion (Poset I) :=
  ⨆ p : Poset I, ⨆ _ : (i,a) ∈ graph p, cone p

theorem decides {p : Poset I} {i : I} {a : ℕ} (h : (i,a) ∈ graph p) :
    cone p ≤ value i a := le_iSup_of_le p (le_iSup_of_le h le_rfl)

theorem total (i : I) : (⨆ a, value i a) = ⊤ := by
  have bound (p : Poset I) : cone p ≤ ⨆ a, value i a := by
    refine cone_le_iSup_iff.mpr (fun q _ => ?_)
    by_cases h : i ∈ support q
    · obtain ⟨a,ha⟩ := mem_support.mp h
      exact ⟨q,le_rfl,a,decides ha⟩
    obtain ⟨r,l,hr⟩ := add h 0
    exact ⟨r,l,0,decides hr⟩
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  exact fun p _ => cone_le.mp (bound p)

theorem exclusive (i : I) (a b : ℕ) (ne : a ≠ b) : value i a ⊓ value i b = ⊥ := by
  by_contra n
  unfold value at n
  obtain ⟨q,nq⟩ := positive_inf_join n
  obtain ⟨hq,nq⟩ := positive_inf_join nq
  obtain ⟨p,np⟩ := positive_inf_join (ne_of_eq_of_ne (inf_comm _ _) nq)
  obtain ⟨hp,np⟩ := positive_inf_join np
  have n := ne_of_eq_of_ne (inf_comm _ _) np
  obtain ⟨r,rp,rq⟩ := cone_compat.mp n
  exact ne (assigns r i a b (stronger.mp rp hp) (stronger.mp rq hq))

theorem partition {J : Type} : PartitionName (value (I := J)) := ⟨total,exclusive⟩

def Supported (s : Set I) (b : Completion (Poset I)) : Prop :=
  ∀ p, cone p ⊓ b ≠ ⊥ → ∃ q, (support q : Set I) ⊆ s ∧ cone q ≤ b ∧ Compatible p q

theorem countable_support {J : Type*} [Countable J] (w : J → Completion (Poset I)) :
    ∃ s : Set I, s.Countable ∧ ∀ j, Supported s (w j) := by
  obtain ⟨D,cnt,read⟩ := (knaster I).ccc.read_countable w
  refine ⟨⋃ q ∈ D, (support q : Set I),cnt.biUnion (fun q _ => (support q).finite_toSet.countable),?_⟩
  intro j p hp
  obtain ⟨q,hq,l,c⟩ := read j p hp
  exact ⟨q,fun _ h => mem_biUnion hq h,l,c⟩

theorem Supported.fresh {s : Set I} {b : Completion (Poset I)}
    (h : Supported s b) {p : Poset I} (hp : cone p ⊓ b ≠ ⊥)
    {i : I} (hi : i ∉ s) (new : i ∉ support p) (n : ℕ) :
    ∃ r ≤ p, cone r ≤ b ∧ cone r ≤ value i n := by
  obtain ⟨q,sub,l,cmp⟩ := h p hp
  obtain ⟨t,tp,tq⟩ := cmp
  classical
  have fn : Functional (graph p ∪ graph q) := by
    have incl : graph p ∪ graph q ⊆ graph t :=
      Finset.union_subset (stronger.mp tp) (stronger.mp tq)
    exact fun j a b ha hb => assigns t j a b (incl ha) (incl hb)
  let u : Poset I := OrderDual.toDual ⟨_,fn⟩
  have up : u ≤ p := stronger.mpr Finset.subset_union_left
  have uq : u ≤ q := stronger.mpr Finset.subset_union_right
  have unused : i ∉ support u := by
    intro e
    obtain ⟨a,ha⟩ := mem_support.mp e
    rcases Finset.mem_union.mp ha with h | h
    · exact new (mem_support.mpr ⟨a,h⟩)
    · exact hi (sub (mem_support.mpr ⟨a,h⟩))
  obtain ⟨r,ru,hr⟩ := add unused n
  exact ⟨r,ru.trans up,(cone_mono (ru.trans uq)).trans l,decides hr⟩

end Cohen

end InfinitaryCombinatorics.Forcing
