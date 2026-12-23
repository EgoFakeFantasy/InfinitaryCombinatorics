import Formalizations.UniversalNull.ReserveTargets

/-! Simultaneous exchanges that keep every row of a forest condition
unchanged. The common target depth can be taken arbitrarily large. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity


variable {Z : Type*} [TopologicalSpace Z] {L : Set Input} {ι : Type} [Fintype ι]
    {A : Type u} [CompleteBooleanAlgebra A]

def Preserves (q : Box Z) (g : Move) := ∀ y : Input, q.row (g • y) = q.row y

theorem across_inside {c d : ι → Cell} (hd : Apart d) (hc : Apart c)
    (cross : ∀ i j, Disjoint (cyl (d i)) (cyl (c j)))
    (sd : support d ⊆ L) (sc : support c ⊆ L) (q : Box Z)
    (same : ∀ i, ∀ y ∈ cyl (d i), ∀ w ∈ cyl (c i), q.row y = q.row w) :
    ∃ g : Move, Inside L g ∧ Preserves q g ∧ Carries g d c := by
  classical
  suffices ∀ s : Finset ι, ∃ g : Move, Inside L g ∧ Preserves q g ∧
      (∀ i ∈ s, ∀ z : Bits, g • put (d i) z = put (c i) z) ∧
      ∀ i ∉ s, ∀ z : Bits, g • put (d i) z = put (d i) z by
    obtain ⟨g,l,p,h,_⟩ := this Finset.univ
    exact ⟨g,l,p,fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp [Inside],by simp [Preserves],by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,l,p,h,k⟩ := ih
    refine ⟨swap _ _ (cross i i) * g, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rw [mul_smul,l _ hy,swap_apply,exchange_out]
      · exact fun u => hy (sd (mem_iUnion.mpr ⟨i,u⟩))
      · exact fun u => hy (sc (mem_iUnion.mpr ⟨i,u⟩))
    · intro y
      rw [mul_smul,swap_apply,← p y]
      by_cases u : g • y ∈ cyl (d i)
      · rw [exchange_left u]
        exact (same i _ u _ (put_mem _ _)).symm
      by_cases v : g • y ∈ cyl (c i)
      · rw [exchange_right (cross i i) v]
        exact same i _ (put_mem _ _) _ v
      rw [exchange_out u v]
    · intro j hj z
      rw [mul_smul,swap_apply]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [k j hi,exchange_left (put_mem _ _),tail_put]
      have ne : i ≠ j := by rintro rfl; contradiction
      rw [h j hj,exchange_out]
      · exact fun a => disjoint_left.mp (cross i j) a (put_mem _ _)
      · exact fun a => disjoint_left.mp (hc ne) a (put_mem _ _)
    intro j hj z
    simp only [Finset.mem_insert,not_or] at hj
    rw [mul_smul,k j hj.2,swap_apply,exchange_out]
    · exact fun a => disjoint_left.mp (hd (Ne.symm hj.1)) a (put_mem _ _)
    · exact fun a => disjoint_left.mp (cross j i) (put_mem _ _) a


theorem sends_preserving (c t : ι → Cell) (hc : Apart c) (sc : support c ⊆ L)
    (st : support t ⊆ L \ support c) (q : Box Z)
    (same : ∀ i, ∀ y ∈ cyl (c i), ∀ w ∈ cyl (t i), q.row y = q.row w)
    (y : ι → Input) (hy : y ∈ rectangle t) (inj : Function.Injective y) :
    ∀ᶠ d in atTop, ∃ g, Sends L c d y g ∧ Preserves q g := by
  obtain ⟨r,hr,mem⟩ := distinct_cells y inj
  filter_upwards [eventually_all.mpr (fun i => slot_basis (r i) (y i) (mem i)),
    eventually_all.mpr (fun i => slot_basis (t i) (y i) (hy i trivial))] with d rd td
  let f := fun i => slot d (y i)
  have apart : Apart f := fun i j ne => (hr ne).mono (rd i) (rd j)
  have sub : support f ⊆ L \ support c := (iUnion_mono td).trans st
  have dis (i j) : Disjoint (cyl (c i)) (cyl (f j)) :=
    disjoint_left.mpr fun _ a b => (sub (mem_iUnion.mpr ⟨j,b⟩)).2 (mem_iUnion.mpr ⟨i,a⟩)
  obtain ⟨g,h,k,w⟩ := across_inside hc apart dis sc (sub.trans sdiff_subset) q
    (fun i _ a _ b => same i _ a _ (td i b))
  exact ⟨g,⟨h,w⟩,k⟩

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


include hb ha in
theorem compresses_of_boxes (α : Dynamics A)
    (dense : ∀ v : A, v ≠ ⊥ → ∃ q : Box Z, ∃ u : A, u ≠ ⊥ ∧ u ≤ v ∧
      ∀ g : Move, Preserves q g → α.map g u = u) :
    Compresses (law b a) α := by
  intro L reg v ne ε pos
  obtain ⟨q,u,nz,le,fix⟩ := dense v ne
  obtain ⟨n,c,t,hc,sc,loss,st,same⟩ := reserved_cells b a hb ha reg q pos
  refine ⟨n,c,hc,sc,loss,?_⟩
  intro no
  have bad : ∀ᶠ x in residual (Point A), ∀ᵐ y ∂inputs b a (Fin (n+1)),
      (x,y) ∉ returns α v L c :=
    (event_le _ (hs := returns_meas α v L c) (ht := MeasurableSet.empty)).mp no.le
  apply nz
  apply bot_unique
  apply (trace_residual_le _ _).mp
  filter_upwards [bad] with x hx
  intro xu
  exfalso
  apply (rectangle_pos b a hb ha t).ne'
  apply (measureReal_eq_zero_iff).mpr
  apply compl_mem_ae_iff.mp
  filter_upwards [hx,collision_free b a hb] with y hy inj
  intro yt
  apply hy
  apply (sends_preserving c t hc sc st q same y yt inj).frequently.mono
  rintro d ⟨g,h,k⟩
  refine ⟨g,h,?_⟩
  exact OrderHomClass.mono x ((fix g k).ge.trans ((α.map g).monotone le)) xu

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
