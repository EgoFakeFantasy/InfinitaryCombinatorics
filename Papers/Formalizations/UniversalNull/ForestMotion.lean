import Formalizations.UniversalNull.KeyExchange

/-! Bounded block permutations with a protected cylinder. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

variable {Z : Type*}

instance : MulAction Move (World Z) where
  smul g x := ⟨fun y => x.val (g⁻¹ • y)⟩
  one_smul x := by change World.mk (fun y => x.val ((1 : Move)⁻¹ • y)) = x; simp
  mul_smul g h x := by
    change World.mk (fun y => x.val ((g*h)⁻¹ • y)) =
      World.mk (fun y => x.val (h⁻¹ • g⁻¹ • y))
    simp [mul_smul]

variable [TopologicalSpace Z]

theorem continuous_move (g : Move) : Continuous (fun x : World Z => g • x) := by
  rw [continuous_def]
  intro U hU x hx
  obtain ⟨p,hp,sub⟩ := hU (g • x) hx
  obtain ⟨⟨w,hw⟩,stable⟩ := regular_move g
  obtain ⟨k,hk⟩ := stable p.depth
  let q : Box Z := {
    row := fun y => p.row (g • y)
    cl := fun y => p.cl _
    width := max w p.width
    depth := k
    away := by
      intro y hy
      rw [show g • y = y from hw y ((le_max_left _ _).trans hy)]
      exact p.away y ((le_max_right _ _).trans hy)
    const := fun y z e => p.const _ _ (hk y z e) }
  refine ⟨q, ?_, ?_⟩
  · intro y
    have h : x.val (g⁻¹ • g • y) ∈ p.row (g • y) := hp _
    rwa [inv_smul_smul] at h
  · intro z hz
    apply sub
    intro y
    have h : z.val (g⁻¹ • y) ∈ p.row (g • g⁻¹ • y) := hz _
    rwa [smul_inv_smul] at h

theorem open_move (g : Move) : IsOpenMap (fun x : World Z => g • x) := by
  intro U hu
  rw [show (fun x : World Z => g • x) '' U = (fun x => g⁻¹ • x) ⁻¹' U by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; simpa using hy, fun h => ⟨_,h,smul_inv_smul g x⟩⟩]
  exact hu.preimage (continuous_move _)

theorem pieces (g : Move) (c : Cell) (y : Input) (hy : y ∈ cyl c) :
    ∃ b d, y ∈ cyl b ∧ cyl b ⊆ cyl c ∧ g • y ∈ cyl d ∧
      ∀ (t : Label Z) x, x ∈ mark t b → g • x ∈ mark t d := by
  obtain ⟨k,hk⟩ := (regular_move g⁻¹).2 c.1
  refine ⟨c, slot k (g • y), hy, Subset.rfl, rfl, ?_⟩
  intro t x hx z hz
  apply hx (g⁻¹ • z)
  have e := hk z (g • y) hz
  simp only [inv_smul_smul] at e
  exact e.trans hy

def root (k : ℕ) : Cell := ⟨0,k,Fin.elim0⟩

theorem mem_root (x : Input) (k : ℕ) : x ∈ cyl (root k) ↔ x.1 = k :=
  ⟨key_of_mem, fun e => Prod.ext e (funext fun i : Fin 0 => i.elim0)⟩

theorem diff_key {c d : Cell} (h : c.2.1 ≠ d.2.1) : Disjoint (cyl c) (cyl d) :=
  disjoint_left.mpr fun _ hx hy => h ((key_of_mem hx).symm.trans (key_of_mem hy))

theorem block (m δ : ℕ) (hm : m ≤ δ) :
    ∃ g : Move, (∀ y : Input, y.1 < m → g • y = (y.1 + δ,y.2)) ∧
      ∀ y : Input, m ≤ y.1 → y.1 < δ → g • y = y := by
  induction m with
  | zero => exact ⟨1, fun y h => False.elim (Nat.not_lt_zero _ h), fun y _ _ => one_smul _ _⟩
  | succ m ih =>
    obtain ⟨g,hg,fg⟩ := ih (by omega)
    have dis : Disjoint (cyl (root m)) (cyl (root (m+δ))) := diff_key (show m ≠ m+δ by omega)
    refine ⟨swap _ _ dis * g, ?_, ?_⟩
    · intro y hy
      rw [mul_smul, swap_apply]
      by_cases h : y.1 < m
      · rw [hg y h, exchange_out]
        · simp only [mem_root]; omega
        · simp only [mem_root]; omega
      have eq : y.1 = m := by omega
      rw [fg y (by omega) (by omega), exchange_left ((mem_root y m).mpr eq)]
      simp [put, tail, root, eq]
    · intro y h k
      rw [mul_smul, fg y (by omega) k, swap_apply, exchange_out]
      · rw [mem_root]; omega
      · rw [mem_root]; omega


theorem protected_block (c : Cell) (m δ : ℕ) (hc : c.2.1 < m) (hm : m ≤ δ) :
    ∃ g : Move, (∀ y ∈ cyl c, g • y = y) ∧
      ∀ y : Input, y.1 < m → y ∉ cyl c → (g • y).1 = y.1 + δ := by
  let d : Cell := ⟨c.1,c.2.1 + δ,c.2.2⟩
  have dis : Disjoint (cyl c) (cyl d) := diff_key (show c.2.1 ≠ c.2.1 + δ by omega)
  obtain ⟨g,hg,_⟩ := block m δ hm
  refine ⟨swap _ _ dis * g, ?_, ?_⟩
  · intro y hy
    have h := key_of_mem hy
    have hd : (y.1 + δ,y.2) ∈ cyl d := by
      refine Prod.ext (congrArg (· + δ) h) ?_
      have aux := congrArg Prod.snd (show KeyFiltration.code c.1 y = c.2 from hy)
      exact aux
    rw [mul_smul, hg y (by omega), swap_apply, exchange_right dis hd]
    exact put_tail hy
  · intro y hy out
    have hd : (y.1 + δ,y.2) ∉ cyl d := by
      intro e
      have k : y.1 + δ = c.2.1 + δ := key_of_mem e
      apply out
      refine Prod.ext (Nat.add_right_cancel k) ?_
      have aux := congrArg Prod.snd (show KeyFiltration.code d.1 (y.1+δ,y.2) = d.2 from e)
      exact aux
    rw [mul_smul, hg y hy, swap_apply, exchange_out _ hd]
    intro h
    have : y.1 + δ = c.2.1 := key_of_mem h
    omega

theorem measurable_put (c : Cell) : Measurable (put c) := by
  unfold put
  refine measurable_const.prodMk (Measurable.of_eval fun n => ?_)
  by_cases h : n < c.1
  · simp only [dif_pos h]; exact measurable_const
  · simp only [dif_neg h]; exact measurable_pi_apply _

theorem measurable_tail (c : Cell) : Measurable (tail c) :=
  Measurable.of_eval fun n => (measurable_pi_apply (n+c.1)).comp measurable_snd

theorem measurable_move (g : Move) : Measurable (fun y : Input => g • y) := by
  refine move_induction Measurable measurable_id ?_ (fun _ _ hf hh => hf.comp hh) g
  intro c d _
  exact Measurable.ite (cyl_measurable c) ((measurable_put d).comp (measurable_tail c))
    (Measurable.ite (cyl_measurable d) ((measurable_put c).comp (measurable_tail d)) measurable_id)

theorem transport (d c : Cell) :
    ∃ g : Move, (∀ y ∈ cyl d, g • y = put c (tail d y)) ∧
      ∀ y ∈ cyl c, g⁻¹ • y ∈ cyl d := by
  let a := root (d.2.1 + c.2.1 + 1)
  have da : Disjoint (cyl d) (cyl a) := diff_key (show d.2.1 ≠ d.2.1 + c.2.1 + 1 by omega)
  have ac : Disjoint (cyl a) (cyl c) := diff_key (show d.2.1 + c.2.1 + 1 ≠ c.2.1 by omega)
  let g := swap _ _ ac * swap _ _ da
  have eq : ∀ y ∈ cyl d, g • y = put c (tail d y) := by
    intro y hy
    unfold g
    rw [mul_smul, swap_apply da, exchange_left hy, swap_apply ac,
      exchange_left (put_mem _ _), tail_put]
  refine ⟨g,eq,fun y hy => ?_⟩
  have e := eq _ (put_mem d (tail c y))
  rw [tail_put, put_tail hy] at e
  rw [← e, inv_smul_smul]
  exact put_mem _ _
end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
