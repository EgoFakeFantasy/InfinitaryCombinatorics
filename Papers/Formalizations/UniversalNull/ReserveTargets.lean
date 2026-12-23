import Formalizations.UniversalNull.ReturnEvent

/-! Reserve a tiny target set in every part of a given condition.
All the source cylinders can then be moved by disjoint exchanges. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

variable {Z : Type*} [TopologicalSpace Z] {L : Set Input} {ι : Type}
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


include hb ha in
theorem trim_point (reg : Region L) (z : Input) {ε : ℝ} (pos : 0 < ε) :
    ∃ K, Region K ∧ K ⊆ L ∧ (law b a).real (L \ K) < ε ∧ z ∉ K := by
  by_cases h : z ∈ L
  · obtain ⟨nl,n,r,rfl⟩ := reg
    have pL : 0 < law b a (support r) := by
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      have p : 0 < law b a (cyl (r i)) :=
        pos_iff_ne_zero.mpr fun e => (mass_pos b a hb ha (r i)).ne' ((measureReal_eq_zero_iff).mpr e)
      exact p.trans_le (measure_mono (subset_iUnion (fun j => cyl (r j)) i))
    obtain ⟨m,c,_,_,hc,eq,mesh,_⟩ :=
      fine_table b a hb r nl (Box.full (Z := Unit)) (lt_min (ENNReal.ofReal_pos.mpr pos) pL)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show z ∈ support c from eq.symm ▸ h)
    have nz : (support r \ cyl (c i)).Nonempty := by
      by_contra no
      have sub : support r ⊆ cyl (c i) := fun y hy => by_contra fun k => no ⟨y,hy,k⟩
      exact (lt_of_lt_of_le (mesh i) (min_le_right _ _)).not_ge (measure_mono sub)
    refine ⟨support r \ cyl (c i),?_,sdiff_subset,?_,fun u => u.2 hi⟩
    · rw [← eq] at nz ⊢
      exact Region.remove hc i nz
    have small := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top
      ((mesh i).trans_le (min_le_left _ _))
    rw [ENNReal.toReal_ofReal pos.le] at small
    apply lt_of_le_of_lt (measureReal_mono _) small
    exact fun y u => by_contra fun k => u.2 ⟨u.1,k⟩
  refine ⟨L,reg,Subset.rfl,?_,h⟩
  simpa using pos

include hb ha in
theorem trim_finite (reg : Region L) (z : ι → Input) (s : Finset ι) {ε : ℝ} (pos : 0 < ε) :
    ∃ K, Region K ∧ K ⊆ L ∧ (law b a).real (L \ K) < ε ∧ ∀ i ∈ s, z i ∉ K := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨L,reg,Subset.rfl,by simpa using pos,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨K,hK,le,loss,avoid⟩ := ih (half_pos pos)
    obtain ⟨D,hD,sub,small,out⟩ := trim_point b a hb ha hK (z i) (half_pos pos)
    refine ⟨D,hD,sub.trans le,?_,?_⟩
    · have inc : L \ D ⊆ (L \ K) ∪ (K \ D) := by
        intro y h
        by_cases hy : y ∈ K
        · exact Or.inr ⟨hy,h.2⟩
        exact Or.inl ⟨h.1,hy⟩
      refine lt_of_le_of_lt ((measureReal_mono inc).trans (measureReal_union_le _ _)) ?_
      linarith
    intro j hj e
    rcases Finset.mem_insert.mp hj with rfl|k
    · exact out e
    exact avoid j k (sub e)

include hb ha in
theorem reserved_cells (reg : Region L) (q : Box Z) {ε : ℝ} (pos : 0 < ε) :
    ∃ n : ℕ, ∃ c t : Fin (n+1) → Cell, Apart c ∧ support c ⊆ L ∧
      (law b a).real (L \ support c) < ε ∧ support t ⊆ L \ support c ∧
      ∀ i, ∀ y ∈ cyl (c i), ∀ w ∈ cyl (t i), q.row y = q.row w := by
  obtain ⟨nl,n,r,rfl⟩ := reg
  obtain ⟨m,d,_,_,_,eq,_,row⟩ := fine_table b a hb r nl q zero_lt_one
  let z := fun i => put (d i) (fun _ => false)
  have hz (i) : z i ∈ cyl (d i) := put_mem _ _
  obtain ⟨K,⟨nk,k,f,rfl⟩,le,loss,off⟩ :=
    trim_finite b a hb ha (show Region (support r) from ⟨nl,n,r,rfl⟩) z Finset.univ pos
  obtain ⟨l,c,_,hl,hc,ec,_,rc⟩ := fine_table b a hb f nk q zero_lt_one
  cases l with
  | zero => contradiction
  | succ l =>
    obtain ⟨u,_,eu,_⟩ := pieces_outside f
    have reserve (j) : ∃ t, cyl t ⊆ cyl (d j) ∩ (support f)ᶜ := by
      have out : z j ∈ support u := eu.symm ▸ (show z j ∈ (support f)ᶜ from off j (Finset.mem_univ j))
      obtain ⟨i,hi⟩ := mem_iUnion.mp out
      obtain ⟨N,hN,hN'⟩ := ((slot_basis _ _ (hz j)).and (slot_basis _ _ hi)).exists
      exact ⟨slot N (z j),fun y h => ⟨hN h,eu ▸ (show y ∈ support u from mem_iUnion.mpr ⟨i,hN' h⟩)⟩⟩
    choose t ht using reserve
    let y := fun i => put (c i) (fun _ => false)
    have hy (i) : y i ∈ cyl (c i) := put_mem _ _
    have sub : support c ⊆ support r := ec.le.trans le
    have pick (i) : ∃ j, y i ∈ cyl (d j) :=
      mem_iUnion.mp (eq.ge (sub (mem_iUnion.mpr ⟨i,hy i⟩)))
    choose j hj using pick
    refine ⟨l,c,fun i => t (j i),hc,sub,by rwa [ec],?_,?_⟩
    · intro w hw
      obtain ⟨i,h⟩ := mem_iUnion.mp hw
      exact ⟨eq.le (mem_iUnion.mpr ⟨j i,(ht (j i) h).1⟩),fun k => (ht (j i) h).2 (ec.le k)⟩
    intro i x hx w hw
    exact ((rc i x hx).trans (rc i _ (hy i)).symm).trans
      ((row _ _ (hj i)).trans (row _ _ (ht (j i) hw).1).symm)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
