import Formalizations.UniversalNull.ForestJoint

/-! Erase all requirements away from finitely many protected cylinders
when the tested property is invariant under their pointwise stabilizer. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

variable {ι : Type*} [Fintype ι] {Z : Type*} [TopologicalSpace Z]

def support (c : ι → Cell) := ⋃ i, cyl (c i)

theorem vacate (c : ι → Cell) (m : ℕ) (lo : ∀ i, (c i).2.1 < m) :
    ∃ g : Move, (∀ y ∈ support c, g • y = y) ∧
      ∀ y : Input, y.1 < m → y ∉ support c → m ≤ (g • y).1 := by
  classical
  let n := Finset.univ.sup (fun i => (c i).1)
  let J := Fin m × (Fin n → Bool)
  let d : J → Cell := fun j => ⟨n,j.1.val,j.2⟩
  have hd : Apart d := by
    intro i j ne
    apply disjoint_left.mpr
    intro y a b
    have e := (show KeyFiltration.code n y = (d i).2 from a).symm.trans b
    have snd := congrArg Prod.snd e
    exact ne (Prod.ext (Fin.ext (congrArg Prod.fst e)) snd)
  let fresh := fun j : J => root (m + (Fintype.equivFin J j).val)
  have big (j) : m ≤ (fresh j).2.1 := Nat.le_add_right ..
  let keep := fun j => cyl (d j) ⊆ support c
  let t := fun j => if keep j then d j else fresh j
  have ht : Apart t := by
    intro i j ne
    unfold t
    split <;> split
    · exact hd ne
    · exact diff_key ((show (d i).2.1 < m from i.1.isLt).trans_le (big j)).ne
    · exact diff_key ((show (d j).2.1 < m from j.1.isLt).trans_le (big i)).ne'
    apply diff_key
    intro e
    exact ne ((Fintype.equivFin J).injective (Fin.ext (Nat.add_left_cancel
      (show m + (Fintype.equivFin J i).val = m + (Fintype.equivFin J j).val from e))))
  obtain ⟨g,hg⟩ := transport_many hd ht
  refine ⟨g,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    have l : y.1 < m := (key_of_mem hi).trans_lt (lo i)
    let j : J := (⟨y.1,l⟩,(KeyFiltration.code n y).2)
    have h : y ∈ cyl (d j) := rfl
    have k : keep j := by
      intro z hz
      apply mem_iUnion.mpr
      have le : (c i).1 ≤ n := Finset.le_sup (f := fun a => (c a).1) (Finset.mem_univ i)
      exact ⟨i,(truncate le (show KeyFiltration.code n z = KeyFiltration.code n y from hz)).trans hi⟩
    rw [hg.on_cell j h,show t j = d j by simp [t,k],put_tail h]
  intro y l hy
  let j : J := (⟨y.1,l⟩,(KeyFiltration.code n y).2)
  have h : y ∈ cyl (d j) := rfl
  have k : ¬ keep j := fun e => hy (e h)
  rw [hg.on_cell j h,show t j = fresh j by simp [t,k]]
  exact big j

theorem compatible_off (c : ι → Cell) (p q : Box Z)
    (hp : p.region.Nonempty) (hq : q.region.Nonempty)
    (overlap : ∀ y ∈ support c, (p.row y ∩ q.row y).Nonempty) :
    ∃ g : Move, (∀ y ∈ support c, g • y = y) ∧
      ∃ x ∈ q.region, g⁻¹ • x ∈ p.region := by
  classical
  let m := p.width + q.width + Finset.univ.sup (fun i => (c i).2.1) + 1
  have lo (i) : (c i).2.1 < m := by
    have h := Finset.le_sup (f := fun j => (c j).2.1) (Finset.mem_univ i)
    unfold m
    omega
  obtain ⟨g,fix,free⟩ := vacate c m lo
  obtain ⟨x,hx⟩ := hp
  obtain ⟨z,hz⟩ := hq
  have chooseRow (y : Input) : ∃ a ∈ p.row y, a ∈ q.row (g • y) := by
    by_cases h : y ∈ support c
    · rw [fix y h]
      obtain ⟨a,ha,hb⟩ := overlap y h
      exact ⟨a,ha,hb⟩
    by_cases l : y.1 < m
    · rw [q.away _ ((show q.width ≤ m by unfold m; omega).trans (free y l h))]
      exact ⟨_,hx y,mem_univ _⟩
    rw [p.away _ (by unfold m at l; omega)]
    exact ⟨_,mem_univ _,hz _⟩
  choose f h₁ h₂ using chooseRow
  refine ⟨g,fix,g • World.mk f,?_,by rw [inv_smul_smul]; exact h₁⟩
  intro y
  have k := h₂ (g⁻¹ • y)
  rwa [smul_inv_smul] at k

def guardOn (P : Set Input) (p : Box Z) : Set (World Z) :=
  {x | ∀ y ∈ P, x.val y ∈ p.row y}

theorem guard_open (c : ι → Cell) (p : Box Z) : IsOpen (guardOn (support c) p) := by
  classical
  let P := {x : World Z | ∀ y ∈ support c, x.val y ∈ p.row y}
  have op : IsOpen P := by
    let r : Box Z := {
      row := fun y => if y ∈ support c then p.row y else univ
      cl := fun y => by split; exact p.cl y; exact isClopen_univ
      width := p.width
      depth := max p.depth (Finset.univ.sup (fun i => (c i).1))
      away := fun y h => by simp [p.away y h]
      const := by
        intro y z e
        have same : y ∈ support c ↔ z ∈ support c := by
          simp only [support,mem_iUnion]
          apply exists_congr
          intro i
          have le := (Finset.le_sup (f := fun j => (c j).1) (Finset.mem_univ i)).trans
            (le_max_right p.depth _)
          change KeyFiltration.code (c i).1 y = _ ↔ KeyFiltration.code (c i).1 z = _
          rw [truncate le e]
        rw [p.const y z (truncate (le_max_left _ _) e),same] }
    have eq : P = r.region := by ext x; simp [P,Box.region,r]
    rw [eq]
    exact r.isOpen
  exact op

variable [CompactSpace Z]

theorem erase_outside (c : ι → Cell) {V : Set (World Z)} (hv : MeasurableSet V)
    (inv : ∀ g : Move, (∀ y ∈ support c, g • y = y) →
      ∀ᶠ x in residual (World Z), g⁻¹ • x ∈ V → x ∈ V)
    (p : Box Z) (hp : p.region.Nonempty)
    (forces : ∀ᶠ x in residual (World Z), x ∈ p.region → x ∈ V) :
    ∀ᶠ x in residual (World Z), (∀ y ∈ support c, x.val y ∈ p.row y) → x ∈ V := by
  let P := {x : World Z | ∀ y ∈ support c, x.val y ∈ p.row y}
  have op : IsOpen P := guard_open c p
  by_contra bad
  have fr : ∃ᶠ x in residual (World Z), x ∈ P ∧ x ∉ V := by
    intro h
    exact bad (h.mono fun _ hn hx => Classical.byContradiction fun nv => hn ⟨hx,nv⟩)
  obtain ⟨U,hu,eu⟩ := hv.compl.residualEq_isOpen
  have same := Filter.eventuallyEqSet_iff.mp eu
  obtain ⟨x,⟨xp,xv⟩,xe⟩ := (fr.and_eventually same).exists
  obtain ⟨q,hq,sq⟩ := (op.inter hu) x ⟨xp,xe.mp xv⟩
  obtain ⟨g,fix,z,hz,hp'⟩ := compatible_off c p q hp ⟨x,hq⟩
    (fun y hy => ⟨_,xp y hy,hq y⟩)
  have tr := tendsto_residual_of_isOpenMap (continuous_move (Z := Z) g⁻¹) (open_move g⁻¹)
  have dense := dense_of_mem_residual ((inv g fix).and ((tr.eventually forces).and same))
  obtain ⟨w,⟨wq,wp⟩,wi,wf,we⟩ := dense.inter_open_nonempty _
    (q.isOpen.inter (p.isOpen.preimage (continuous_move g⁻¹))) ⟨z,hz,hp'⟩
  exact (we.mpr (sq wq).2) (wi (wf wp))

theorem fixed_base {V : Set (World Z)} (hv : MeasurableSet V)
    (inv : ∀ g : Move, ∀ᶠ x in residual (World Z), g • x ∈ V ↔ x ∈ V)
    (pos : ∃ᶠ x in residual (World Z), x ∈ V) : ∀ᶠ x in residual (World Z), x ∈ V := by
  obtain ⟨U,hu,eu⟩ := hv.residualEq_isOpen
  have same := Filter.eventuallyEqSet_iff.mp eu
  obtain ⟨x,hx,he⟩ := (pos.and_eventually same).exists
  obtain ⟨p,hp,sub⟩ := hu x (he.mp hx)
  have h := erase_outside (fun i : Empty => i.elim) hv
    (fun g _ => (inv g⁻¹).mono fun _ e => e.mp) p ⟨x,hp⟩
    (same.mono fun _ e hy => e.mpr (sub hy))
  exact h.mono fun _ he => he (by simp [support])


open MeasureTheory

/-- The distribution tested on a rectangle is determined by constraints
inside its coordinate cylinders. The tuple law need not be independent. -/
theorem erase_section_mass (μ : Measure (ι → Input)) [IsFiniteMeasure μ]
    (c : ι → Cell) {E : Set (World Z × (ι → Input))} (hE : MeasurableSet E)
    (inv : ∀ g : Move, ∀ᶠ x in residual (World Z), ∀ᵐ y ∂μ,
      (g • x,fun i => g • y i) ∈ E ↔ (x,y) ∈ E)
    (p : Box Z) (hp : p.region.Nonempty)
    {B : Set ENNReal} (hB : MeasurableSet B)
    (forces : ∀ᶠ x in residual (World Z), x ∈ p.region →
      μ (rectangle c ∩ Prod.mk x ⁻¹' E) ∈ B) :
    ∀ᶠ x in residual (World Z), (∀ y ∈ support c, x.val y ∈ p.row y) →
      μ (rectangle c ∩ Prod.mk x ⁻¹' E) ∈ B := by
  have hc : MeasurableSet (rectangle c) := MeasurableSet.univ_pi fun i => cyl_measurable _
  have hm : Measurable (fun x => μ (rectangle c ∩ Prod.mk x ⁻¹' E)) :=
    measurable_measure_prodMk_left (ν := μ) ((hc.preimage measurable_snd).inter hE)
  refine erase_outside c (hm hB) ?_ p hp forces
  intro g fix
  filter_upwards [inv g⁻¹] with x hx
  have eq : μ (rectangle c ∩ Prod.mk (g⁻¹ • x) ⁻¹' E) =
      μ (rectangle c ∩ Prod.mk x ⁻¹' E) := by
    apply measure_congr
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [hx] with y hy
    by_cases h : y ∈ rectangle c
    · have e : (fun i => g⁻¹ • y i) = y := funext fun i =>
        inv_smul_eq_iff.mpr (fix _ (mem_iUnion.mpr ⟨i,h i (mem_univ _)⟩)).symm
      rw [e] at hy
      exact and_congr Iff.rfl hy
    exact iff_of_false (fun t => h t.1) (fun t => h t.1)
  intro h
  change μ (rectangle c ∩ Prod.mk x ⁻¹' E) ∈ B
  rwa [← eq]

/-- Base case of the finite-input statement in the same section order. -/
theorem fixed_empty [Nonempty Z] [IsEmpty ι]
    (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})
    {E : Set (World Z × (ι → Input))} (hE : MeasurableSet E) :
    (∀ g : Move, ∀ᶠ x in residual (World Z), ∀ᵐ y ∂inputs b a ι,
      (g • x,fun i => g • y i) ∈ E ↔ (x,y) ∈ E) ↔
    Generated (residual (World Z)) (inputs b a ι) rectangle labels E := by
  let c : ι → Cell := isEmptyElim
  let z : ι → Input := isEmptyElim
  have hc : Apart c := fun i => isEmptyElim i
  refine fixed_of_local_extraction b a hb ha hc ?_ hE
  intro U hu inv pos
  let V := {x : World Z | (x,z) ∈ U}
  have hv : MeasurableSet V := measurable_prodMk_right hu
  have hi (g : Move) : ∀ᶠ x in residual (World Z), g • x ∈ V ↔ x ∈ V := by
    filter_upwards [inv g] with x hx
    obtain ⟨y,hy⟩ := hx.exists
    rw [show (fun i => g • y i) = z from Subsingleton.elim _ _, show y = z from Subsingleton.elim _ _] at hy
    exact hy
  have hp : ∃ᶠ x in residual (World Z), x ∈ V := by
    apply pos.mono
    intro x nx
    obtain ⟨y,_,hy⟩ := nonempty_of_measure_ne_zero nx
    rw [show y = z from Subsingleton.elim _ _] at hy
    exact hy
  refine ⟨isEmptyElim,fun i => isEmptyElim i,?_⟩
  filter_upwards [fixed_base hv hi hp] with x hx
  exact Eventually.of_forall fun y _ _ => by rw [show y = z from Subsingleton.elim _ _]; exact hx
end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
