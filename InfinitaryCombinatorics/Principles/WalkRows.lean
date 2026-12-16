import InfinitaryCombinatorics.Principles.Coherence

/-! A minimal step only uses cofinality and descent. A club sequence
adds closure at limit levels and the usual predecessor at a successor.
No coherence, order-type bound or thinness is built into either notion. -/
namespace InfinitaryCombinatorics
open Set
universe u
variable {X : Type u} [LinearOrder X]

structure WalkRows (X : Type u) [LinearOrder X] where
  C : X → Set X
  below : ∀ z, C z ⊆ Iio z
  cofinal : ∀ {i z}, i < z → ∃ t ∈ C z, i ≤ t

namespace WalkRows
variable [WellFoundedLT X] (W : WalkRows X)

noncomputable def step {i z : X} (h : i < z) : X :=
  wellFounded_lt.min (W.C z ∩ Ici i) (by
    obtain ⟨t,ht,h'⟩ := W.cofinal h
    exact ⟨t,ht,h'⟩)

theorem step_mem {i z : X} (h : i < z) : W.step h ∈ W.C z ∩ Ici i :=
  wellFounded_lt.min_mem _ _

theorem step_lt {i z : X} (h : i < z) : W.step h < z :=
  W.below z (W.step_mem h).1

theorem step_le {i z t : X} (h : i < z) (ht : t ∈ W.C z) (hi : i ≤ t) : W.step h ≤ t :=
  WellFoundedLT.min_le (s := W.C z ∩ Ici i) ⟨ht,hi⟩

theorem step_eq_iff {i z : X} (h : i < z) : W.step h = i ↔ i ∈ W.C z :=
  ⟨fun e => e ▸ (W.step_mem h).1,fun m => le_antisymm (W.step_le h m le_rfl) (W.step_mem h).2⟩

theorem step_mono {i j z : X} (l : i ≤ j) (h : j < z) : W.step (l.trans_lt h) ≤ W.step h :=
  W.step_le _ (W.step_mem h).1 (l.trans (W.step_mem h).2)

end WalkRows

structure ClubSequence (X : Type u) [LinearOrder X] extends WalkRows X where
  club : ∀ z ∈ PcfProject.StrictLimitPoints univ, ClubBelow (C z) z
  successor : ∀ {i z}, i ⋖ z → C z = {i}

namespace ClubSequence

def predecessors (z : X) := {y | y < z ∧ ∀ t < z, t ≤ y}

theorem predecessor {i z : X} (h : i < z) (hz : z ∉ PcfProject.StrictLimitPoints univ) :
    ∃ a ∈ predecessors z, i ≤ a := by
  have hn : ¬ ∀ a < z, ∃ b, a < b ∧ b < z := fun he => hz ⟨⟨i,h⟩,fun a ha => by
    obtain ⟨b,hb,hb'⟩ := he a ha
    exact ⟨b,mem_univ _,hb,hb'⟩⟩
  push Not at hn
  obtain ⟨a,ha,hm⟩ := hn
  have hp : a ∈ predecessors z := ⟨ha,fun t ht => le_of_not_gt fun h' => ht.not_ge (hm t h')⟩
  exact ⟨a,hp,hp.2 i h⟩

/-- Normalize the nonlimit levels of an arbitrary assignment of clubs. -/
noncomputable def ofLimits (D : X → Set X)
    (hd : ∀ z ∈ PcfProject.StrictLimitPoints univ, ClubBelow (D z) z) :
    ClubSequence X := by
  classical
  let C (z : X) := if z ∈ PcfProject.StrictLimitPoints univ then D z else predecessors z
  refine ⟨⟨C,?_,?_⟩,?_,?_⟩
  · intro z
    unfold C
    split
    · exact (hd _ ‹_›).1
    exact fun _ ht => ht.1
  · intro i z hiz
    unfold C
    split
    · obtain ⟨t,ht,hi,_⟩ := (hd z ‹_›).2.1.2 i hiz
      exact ⟨t,ht,hi.le⟩
    exact predecessor hiz ‹_›
  · intro z hz
    simpa [C,hz] using hd z hz
  intro i z h
  have no : z ∉ PcfProject.StrictLimitPoints univ := by
    intro hz
    obtain ⟨t,_,l,r⟩ := hz.2 i h.lt
    exact h.2 l r
  change C z = {i}
  rw [show C z = predecessors z by simp [C,no]]
  ext a
  exact ⟨fun ha => le_antisymm (le_of_not_gt fun l => h.2 l ha.1) (ha.2 _ h.lt),
    fun e => by
      obtain rfl := mem_singleton_iff.mp e
      exact ⟨h.lt,fun _ ht => le_of_not_gt fun l => h.2 l ht⟩⟩

open scoped Classical in
theorem ofLimits_apply (D : X → Set X) (hd : ∀ z ∈ PcfProject.StrictLimitPoints univ, ClubBelow (D z) z) (z : X) :
    (ofLimits D hd).C z =
      if z ∈ PcfProject.StrictLimitPoints univ then D z else predecessors z := by
  classical
  rfl

theorem empty_of_isMin (C : ClubSequence X) {z : X} (hz : IsMin z) : C.C z = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ h => (C.below z h : _ < z).not_ge (hz (C.below z h).le)

end ClubSequence
end InfinitaryCombinatorics
