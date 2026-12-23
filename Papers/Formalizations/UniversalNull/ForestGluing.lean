import Formalizations.UniversalNull.ForestMotion

/-! Simultaneous placement of arbitrary stronger forest conditions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

variable {Z : Type*} [TopologicalSpace Z]

private theorem separate {n m : ℕ} (d : Fin n → Cell)
    (low : ∀ i, (d i).2.1 < m)
    (dis : Pairwise (fun i j => Disjoint (cyl (d i)) (cyl (d j)))) :
    ∃ f : Fin n → Move, (∀ i, ∀ y ∈ cyl (d i), f i • y = y) ∧
      (∀ i, ∀ y : Input, y.1 < m → y ∉ cyl (d i) → m ≤ (f i • y).1) ∧
      ∀ i j, ∀ y z : Input, y.1 < m → z.1 < m → f i • y = f j • z → i = j := by
  let δ := fun i : Fin n => (i.val + 1) * m
  have big (i : Fin n) : m ≤ δ i := Nat.le_mul_of_pos_left m (Nat.succ_pos _)
  choose f fix shift using fun i => protected_block (d i) m (δ i) (low i) (big i)
  have high (i) (y : Input) (hy : y.1 < m) (out : y ∉ cyl (d i)) : m ≤ (f i • y).1 := by
    rw [shift i y hy out]
    exact (big i).trans (Nat.le_add_left ..)
  refine ⟨f,fix,high,?_⟩
  have sep (i j : Fin n) (h : i < j) : δ i + m ≤ δ j := by
    unfold δ
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right m (Nat.succ_le_succ h)
  intro i j y z hy hz e
  by_contra ne
  by_cases a : y ∈ cyl (d i)
  · rw [fix i y a] at e
    by_cases b : z ∈ cyl (d j)
    · rw [fix j z b] at e
      exact disjoint_left.mp (dis ne) a (e.symm ▸ b)
    exact hy.not_ge (e.symm ▸ high j z hz b)
  by_cases b : z ∈ cyl (d j)
  · rw [fix j z b] at e
    exact hz.not_ge (e ▸ high i y hy a)
  have k := congrArg Prod.fst e
  rw [shift i y hy a, shift j z hz b] at k
  rcases lt_or_gt_of_ne ne with h|h
  · have := sep i j h; omega
  · have := sep j i h; omega

theorem placement (c : Cell) : BasicPlacement (basics Z) cyl mark
    (fun (g : Move) x => g • x) (fun g y => g • y) (cyl c) := by
  classical
  rintro _ ⟨p,rfl,x₀,h₀⟩
  obtain ⟨n,d,t,cov,dis,rows⟩ := partition p c
  refine ⟨n,d,t,cov,dis,fun i => ⟨x₀,fun y hy => ?_⟩,?_⟩
  · rw [← rows i y hy]; exact h₀ y
  intro V hV sub
  choose r eq ne using hV
  choose x hx using ne
  let m := p.width + c.2.1 + 1 + Finset.univ.sup (fun i => (r i).width)
  have low (i) : (d i).2.1 < m := by
    have h := put_mem (d i) (fun _ => false)
    have k : (d i).2.1 = c.2.1 :=
      key_of_mem (show put (d i) _ ∈ cyl c by rw [← cov]; exact mem_iUnion.mpr ⟨i,h⟩)
    unfold m
    omega
  obtain ⟨f,fix,high,inj⟩ := separate d low dis
  have glue (w : Input) : ∃ a ∈ p.row w, ∀ i (y : Input), y.1 < m → f i • y = w →
      a = (x i).val y := by
    by_cases hit : ∃ i, ∃ y : Input, y.1 < m ∧ f i • y = w
    · obtain ⟨i,y,hy,rfl⟩ := hit
      refine ⟨(x i).val y,?_,?_⟩
      · by_cases h : y ∈ cyl (d i)
        · rw [fix i y h,rows i y h]
          exact sub i (hx i) y h
        rw [p.away _ (le_trans (show p.width ≤ m by unfold m; omega) (high i y hy h))]
        exact mem_univ _
      intro j z hz e
      obtain rfl := inj j i z y hz hy e
      rw [MulAction.injective (f j) e]
    exact ⟨_,h₀ w,fun i y hy e => False.elim (hit ⟨i,y,hy,e⟩)⟩
  choose a ha agree using glue
  refine ⟨fun i => (f i)⁻¹,fun i y hy => ?_,⟨⟨a⟩,ha,mem_iInter.mpr fun i => ?_⟩⟩
  · exact inv_smul_eq_iff.mpr (fix i y hy).symm
  rw [eq i]
  intro y
  change a (((f i)⁻¹)⁻¹ • y) ∈ (r i).row y
  rw [inv_inv]
  by_cases h : y.1 < m
  · rw [agree _ i y h rfl]
    have hr : x i ∈ (r i).region := (eq i) ▸ hx i
    exact hr y
  have le := Finset.le_sup (f := fun j => (r j).width) (Finset.mem_univ i)
  rw [(r i).away y (by unfold m at h; omega)]
  exact mem_univ _

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
