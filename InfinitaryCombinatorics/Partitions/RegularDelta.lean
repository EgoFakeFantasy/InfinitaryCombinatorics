import InfinitaryCombinatorics.Partitions.PairPartition
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.Zorn

/-! Indexed Δ-systems of regular uncountable size. After fixing the
support size, take a largest root that still occurs κ times. Every
non-root digit now has fewer than κ occurrences, so any maximal
pairwise disjoint family of remainders has size κ. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u
variable {I V : Type u} {κ : Cardinal.{u}}

/-- Thin an indexed family, retaining the original indices. -/
theorem regular_fiber {K : Type u} (reg : κ.IsRegular) {S : Set I} (size : #S = κ)
    (f : I → K) (small : #K < κ) :
    ∃ T ⊆ S, #T = κ ∧ ∃ k, ∀ i ∈ T, f i = k := by
  let g (i : S) := f i.val
  obtain ⟨a,ha⟩ := full_size_fiber g (reg.aleph0_le.trans_eq size.symm)
    (by rw [size,reg.cof_ord]; exact small)
  let e (i : g ⁻¹' {a}) := i.val.val
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext (Subtype.ext eq)
  refine ⟨range e,range_subset_iff.mpr (fun i => i.val.property),?_,a,?_⟩
  · simpa only [lift_id,ha,size] using mk_range_eq_of_injective inj
  rintro _ ⟨i,rfl⟩
  exact i.property

private theorem disjoint_remainders (reg : κ.IsRegular) {S : Set I} (size : #S = κ)
    (f : I → Finset V) (few : ∀ a, #{i ∈ S | a ∈ f i} < κ) :
    ∃ T ⊆ S, #T = κ ∧ T.Pairwise fun i j => Disjoint (f i) (f j) := by
  classical
  let W : Set (Set I) := {T | T ⊆ S ∧ T.Pairwise fun i j => Disjoint (f i) (f j)}
  have chain : ∀ c ⊆ W, IsChain (· ⊆ ·) c → ∃ T ∈ W, ∀ U ∈ c, U ⊆ T := by
    intro c sub hc
    refine ⟨⋃₀ c,⟨sUnion_subset fun t ht => (sub ht).1,?_⟩,fun _ ht => subset_sUnion_of_mem ht⟩
    rintro i ⟨U,hU,hi⟩ j ⟨V,hV,hj⟩ ne
    rcases hc.total hU hV with l | l
    · exact (sub hV).2 (l hi) hj ne
    exact (sub hU).2 hi (l hj) ne
  obtain ⟨T,m⟩ := zorn_subset W chain
  obtain ⟨sub,disj⟩ := m.prop
  refine ⟨T,sub,le_antisymm ((mk_le_mk_of_subset sub).trans_eq size) ?_,disj⟩
  by_contra! lt
  let C := ⋃ j ∈ T, (f j : Set V)
  have small : #C < κ := (card_biUnion_lt_iff_forall_of_isRegular reg lt).mpr
    (fun j _ => (mk_lt_aleph0_iff.mpr (f j).finite_toSet.to_subtype).trans_le reg.aleph0_le)
  have cover : S ⊆ T ∪ ⋃ a ∈ C, {i ∈ S | a ∈ f i} := by
    intro i hi
    by_cases mem : i ∈ T
    · exact Or.inl mem
    right
    by_contra miss
    have sep (j) (hj : j ∈ T) : Disjoint (f i) (f j) :=
      Finset.disjoint_left.mpr fun a ha hb =>
        miss (mem_biUnion (mem_biUnion hj hb) ⟨hi,ha⟩)
    have ok : insert i T ∈ W := by
      refine ⟨insert_subset hi sub,?_⟩
      rintro j (rfl|hj) k (rfl|hk) ne
      · exact (ne rfl).elim
      · exact sep k hk
      · exact (sep j hj).symm
      exact disj hj hk ne
    exact mem (m.le_of_ge ok (subset_insert _ _) (mem_insert _ _))
  exact (size.ge.trans (mk_le_mk_of_subset cover)).not_gt
    ((mk_union_le _ _).trans_lt (add_lt_of_lt reg.aleph0_le lt
      ((card_biUnion_lt_iff_forall_of_isRegular reg small).mpr (fun a _ => few a))))

theorem regular_delta_system (reg : κ.IsRegular) (unc : ℵ₀ < κ)
    {S : Set I} (size : #S = κ) (f : I → Finset V) :
    ∃ T ⊆ S, ∃ r : Finset V, #T = κ ∧ (∀ i ∈ T, r ⊆ f i) ∧
      T.Pairwise fun i j => (f i : Set V) ∩ (f j : Set V) = ↑r := by
  classical
  have small : #(ULift.{u} ℕ) ≤ ℵ₀ := mk_le_aleph0_iff.mpr inferInstance
  obtain ⟨U,sub,big,d,val⟩ := regular_fiber reg size (fun i => ULift.up.{u} (f i).card)
    (small.trans_lt unc)
  let n := d.down
  have eq (i) (hi : i ∈ U) : (f i).card = n := congrArg ULift.down (val i hi)
  let cone (r : Finset V) := {i ∈ U | r ⊆ f i}
  let ranks := {m | ∃ r : Finset V, r.card = m ∧ #(cone r) = κ}
  have fin : ranks.Finite := by
    apply (finite_le_nat n).subset
    rintro _ ⟨r,rfl,h⟩
    have ne : (cone r).Nonempty := by
      by_contra empty
      rw [not_nonempty_iff_eq_empty.mp empty,mk_eq_zero (∅ : Set I)] at h
      exact (aleph0_pos.trans unc).ne h
    obtain ⟨i,hi⟩ := ne
    exact (Finset.card_le_card hi.2).trans_eq (eq i hi.1)
  have zero : 0 ∈ ranks := ⟨∅,rfl,by simpa [cone] using big⟩
  obtain ⟨m,hm⟩ := fin.exists_maximal ⟨0,zero⟩
  obtain ⟨r,rfl,hr⟩ := hm.1
  have few (a) : #{i ∈ cone r | a ∈ f i \ r} < κ := by
    by_contra! many
    have sub' : {i ∈ cone r | a ∈ f i \ r} ⊆ cone (insert a r) := by
      rintro i ⟨hi,ha⟩
      exact ⟨hi.1,Finset.insert_subset (Finset.mem_sdiff.mp ha).1 hi.2⟩
    have non : a ∉ r := by
      intro ha
      have e : {i ∈ cone r | a ∈ f i \ r} = ∅ :=
        eq_empty_of_forall_notMem fun _ h => (Finset.mem_sdiff.mp h.2).2 ha
      rw [e,mk_eq_zero (∅ : Set I)] at many
      exact (aleph0_pos.trans unc).not_ge many
    have full : #(cone (insert a r)) = κ := le_antisymm
      ((mk_le_mk_of_subset (show cone (insert a r) ⊆ U from fun _ h => h.1)).trans_eq big)
      (many.trans (mk_le_mk_of_subset sub'))
    exact Nat.not_succ_le_self _ (hm.le ⟨insert a r,Finset.card_insert_of_notMem non,full⟩)
  obtain ⟨T,ts,t,disj⟩ := disjoint_remainders reg hr (fun i => f i \ r) few
  refine ⟨T,fun i hi => sub (ts hi).1,r,t,fun i hi => (ts hi).2,?_⟩
  intro i hi j hj ne
  ext a
  constructor
  · intro hit
    by_contra miss
    exact Finset.disjoint_left.mp (disj hi hj ne)
      (Finset.mem_sdiff.mpr ⟨hit.1,miss⟩) (Finset.mem_sdiff.mpr ⟨hit.2,miss⟩)
  exact fun ha => ⟨(ts hi).2 ha,(ts hj).2 ha⟩

end InfinitaryCombinatorics
