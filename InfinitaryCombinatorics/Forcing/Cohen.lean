import InfinitaryCombinatorics.Forcing.Completion
import InfinitaryCombinatorics.Partitions.Bounds

/-! Finite partial functions on an arbitrary set of coordinates, with
natural number values. The Knaster argument thins once for the root and
once for the countably many possible assignments on it. -/

namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Cohen

def Functional {I : Type u} (s : Finset (I × ℕ)) :=
  ∀ i m n, (i,m) ∈ s → (i,n) ∈ s → m = n

abbrev Poset (I : Type u) := OrderDual {s : Finset (I × ℕ) // Functional s}

variable {I : Type u}
def graph (p : Poset I) : Finset (I × ℕ) := (OrderDual.ofDual p).val

theorem assigns (p : Poset I) : Functional (graph p) := (OrderDual.ofDual p).property

theorem stronger {p q : Poset I} : p ≤ q ↔ graph q ⊆ graph p := Iff.rfl

def empty (I : Type u) : Poset I := OrderDual.toDual ⟨∅,by simp [Functional]⟩

instance : Nonempty (Poset I) := ⟨empty I⟩

noncomputable def support (p : Poset I) : Finset I := by
  classical
  exact (graph p).image Prod.fst

theorem mem_support {p : Poset I} {i : I} : i ∈ support p ↔ ∃ n, (i,n) ∈ graph p := by
  classical
  simp [support]

theorem add {p : Poset I} {i : I} (fresh : i ∉ support p) (n : ℕ) :
    ∃ q ≤ p, (i,n) ∈ graph q := by
  classical
  have ok : Functional (insert (i,n) (graph p)) := by
    intro j a b ha hb
    simp only [Finset.mem_insert,Prod.mk.injEq] at ha hb
    rcases ha with ⟨rfl,rfl⟩ | ha
    · rcases hb with ⟨_,e⟩ | hb
      · exact e.symm
      · exact False.elim (fresh (mem_support.mpr ⟨_,hb⟩))
    · rcases hb with ⟨rfl,rfl⟩ | hb
      · exact False.elim (fresh (mem_support.mpr ⟨_,ha⟩))
      · exact assigns p _ _ _ ha hb
  exact ⟨OrderDual.toDual ⟨_,ok⟩,stronger.mpr (Finset.subset_insert _ _),Finset.mem_insert_self _ _⟩

theorem compatible {p q : Poset I} (agree : ∀ i a b, (i,a) ∈ graph p →
    (i,b) ∈ graph q → a = b) : Compatible p q := by
  classical
  have ok : Functional (graph p ∪ graph q) := by
    intro i a b ha hb
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact assigns p _ _ _ ha hb
    · exact agree _ _ _ ha hb
    · exact (agree _ _ _ hb ha).symm
    · exact assigns q _ _ _ ha hb
  exact ⟨OrderDual.toDual ⟨_,ok⟩,stronger.mpr Finset.subset_union_left,
    stronger.mpr Finset.subset_union_right⟩

theorem knaster (I : Type u) : Knaster (Poset I) := by
  classical
  intro A big
  have size : ℵ₁ ≤ #A := by
    rwa [aleph_one_le_iff,← not_le,le_aleph0_iff_set_countable]
  obtain ⟨T,ta,r,ht,root,delta⟩ := delta_system size support
  have large : ¬ T.Countable := fun h =>
    aleph0_lt_aleph_one.not_ge (ht.symm.le.trans (le_aleph0_iff_set_countable.mpr h))
  have ex (p : Poset I) (i : r) : ∃ n, p ∈ T → (i.val,n) ∈ graph p := by
    by_cases h : p ∈ T
    · obtain ⟨n,hn⟩ := mem_support.mp (root p h i.property)
      exact ⟨n,fun _ => hn⟩
    · exact ⟨0,fun e => False.elim (h e)⟩
  choose f hf using ex
  have fiber : ∃ g : r → ℕ, ¬ {p ∈ T | f p = g}.Countable := by
    by_contra! h
    have small : (⋃ g : r → ℕ, {p ∈ T | f p = g}).Countable := countable_iUnion h
    apply large
    apply small.mono
    intro p hp
    exact subset_iUnion (fun g => {q ∈ T | f q = g}) (f p) (show p ∈ {q ∈ T | f q = f p} from ⟨hp,rfl⟩)
  obtain ⟨g,hg⟩ := fiber
  refine ⟨{p ∈ T | f p = g},fun p hp => ta hp.1,hg,?_⟩
  intro p hp q hq ne
  apply compatible
  intro i a b ha hb
  have hi : i ∈ r := by
    change i ∈ (r : Set I)
    rw [← delta hp.1 hq.1 ne]
    exact ⟨mem_support.mpr ⟨a,ha⟩,mem_support.mpr ⟨b,hb⟩⟩
  have same := congrFun (hp.2.trans hq.2.symm) (⟨i,hi⟩ : r)
  exact (assigns p i _ _ ha (hf p ⟨i,hi⟩ hp.1)).trans
    (same.trans (assigns q i _ _ (hf q ⟨i,hi⟩ hq.1) hb))

theorem ccc (I : Type u) : ChainCondition ℵ₁ (Completion (Poset I)) :=
  (knaster I).ccc.completion

theorem countable_basis [Countable I] : (range (cone (P := Poset I))).Countable :=
  by
    letI : Countable (Poset I) := inferInstanceAs (Countable {s : Finset (I × ℕ) // Functional s})
    exact countable_range _

end Cohen

end InfinitaryCombinatorics.Forcing
