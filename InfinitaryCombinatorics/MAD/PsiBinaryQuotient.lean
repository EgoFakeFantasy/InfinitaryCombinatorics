import InfinitaryCombinatorics.MAD.PsiHeavyWindows

/-!
# Connected and zero-dimensional finite grouping quotients

Hrušák–García Ferreira, Lemma 5.7, Corollary 5.8, Theorem 5.10
and Corollary 5.11(2). The very same quotient works. Connectedness
alone is not a singleton conclusion; the latter uses the clopen
separation obtained from the local Sacks trace calculation.
-/
namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set Cardinal MADTheory MADTheory.Grouping TopologicalSpace Invariants

variable {A B : Set (Set ℕ)}

/-- Both sides of a nontrivial partition have continuum support.
The universal condition includes the complementary partition. -/
def WidePartitions (A : Set (Set ℕ)) : Prop :=
  ∀ (C : Set A) (D : Set ℕ), Partitions C D → ¬ InIdeal A D → ¬ InIdeal A Dᶜ →
    𝔠 ≤ #(support A D)

theorem wide_of_a_eq_c (ha : MAD A) (h : almostDisjointnessNumber = 𝔠) :
    WidePartitions A := by
  intro C D _ p _
  have sub : traces A D ⊆ Subtype.val '' support A D := by
    rintro a ⟨m,k⟩
    exact ⟨⟨a,m⟩,k,rfl⟩
  exact h.ge.trans ((positive_trace_bound ha p).trans
    ((mk_le_mk_of_subset sub).trans mk_image_le))

theorem grouped_partitioner {Y : Type} (q : A → Y) {C : Set (family q)} {D : Set ℕ}
    (h : Partitions C D) : Partitions (parent q ⁻¹' C) D := by
  constructor
  · exact fun a m => (h.1 _ m).subset fun _ u => ⟨row_subset q a u.1,u.2⟩
  exact fun a m => (h.2 _ m).subset fun _ u => ⟨row_subset q a u.1,u.2⟩

theorem connected_of_wide {Y : Type} (q : A → Y) (fin : ∀ y, {a | q a = y}.Finite)
    (ha : MAD A) (hw : WidePartitions A) (meet : Meets A (family q)) :
    IsConnected (remainder (family q)) := by
  refine (no_partitioner_iff_connected (Grouping.mad q fin ha)).mpr ?_
  intro C D h
  rw [identical_ideal q fin,identical_ideal q fin]
  by_contra! small
  have r := grouped_partitioner q h
  have t : ¬ InIdeal A (Dᶜ)ᶜ := fun m => small.1
    (m.mono (fun _ hy nn => nn hy))
  obtain ⟨b,m,hb,kb⟩ := meet _ _ (hw _ _ r small.1 small.2)
    (hw _ _ r.compl small.2 t)
  by_cases c : (⟨b,m⟩ : family q) ∈ C
  · exact kb ((h.1 _ c).subset fun _ u => ⟨u.2,u.1⟩)
  exact hb ((h.2 _ c).subset fun _ u => ⟨u.2,u.1⟩)

/-- The complete map data, with equality of ideals on all sets of naturals. -/
def BinaryImage (A B : Set (Set ℕ)) : Prop :=
  (∀ s, InIdeal B s ↔ InIdeal A s) ∧
    ∃ f : PsiSpace A → PsiSpace B, Continuous f ∧ IsClosedMap f ∧
      Function.Surjective f ∧ Binary f ∧ ∀ n, f (nat n) = nat n

/-- Theorem 5.10 and Lemma 5.7. For every MAD family, not only some
MAD family of size continuum. The added conclusion for wide partitions
is about the same image and does not require changing it a second time. -/
theorem exists_binary_image (ha : MAD A) :
    ∃ B, MAD B ∧ BinaryImage A B ∧
      IsTopologicalBasis {s : Set (PsiBeta B) | IsClopen s} ∧
      IsTopologicalBasis {s : Set (remainder B) | IsClopen s} ∧
      (WidePartitions A → IsConnected (remainder B) ∧ Mrowka B) := by
  obtain ⟨q,h,m⟩ := binary_matching (A := A)
  have same := identical_ideal q h.finite
  have hb := Grouping.mad q h.finite ha
  have base := bases_of_meets ha hb.1.2 same m
  refine ⟨_,hb,⟨same,project q,project_continuous q,project_closed q h.finite,
    project_onto q,project_binary q h.finite ha.1.2 h,fun _ => rfl⟩,base.1,base.2,?_⟩
  intro wide
  have conn := connected_of_wide q h.finite ha wide m
  letI := disconnected_of_meets ha hb.1.2 same m
  obtain ⟨y,hy⟩ := conn.nonempty
  exact ⟨conn,hb,y,(Set.subsingleton_iff_singleton hy).mp conn.isPreconnected.subsingleton⟩

/-- Corollaries 5.8 and 5.11(2) with an explicit bound of two on
the size of the fibres. In particular no CH hypothesis is needed. -/
theorem exists_mrowka_image (ha : MAD A) (h : almostDisjointnessNumber = 𝔠) :
    ∃ B, Mrowka B ∧ BinaryImage A B := by
  obtain ⟨B,_,b,_,_,k⟩ := exists_binary_image ha
  exact ⟨B,(k (wide_of_a_eq_c ha h)).2,b⟩

end InfinitaryCombinatorics.TBE.PsiSpace
