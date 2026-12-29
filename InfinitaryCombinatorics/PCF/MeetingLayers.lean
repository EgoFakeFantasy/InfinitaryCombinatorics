import InfinitaryCombinatorics.PCF.CellRefinement
import InfinitaryCombinatorics.PCF.RowHistory

/-!
# Predetermined layers for finite histories of PCF bounds

Choose all the layers before looking at a sequence of points. The actual
descent through the cells is allowed to depend on that sequence. The record
at stage n consists of the first n columns of regular factors, one per cell
encountered along each row.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u

variable {κ : Cardinal.{u}} {X Y : Type u}

/-- The preselected layers retain every countable set of rows whose
columns through the current stage all have spectrum bounded by κ.
Every cell containing more than ℵ₁ points must decrease strictly. -/
theorem QuietThrough.meeting_layers (h : QuietThrough κ) (hk : ℵ₁ < κ) (size : #X ≤ κ) :
    ∃ L : ℕ → Set (Set (Set X)), (∀ n, CellLayer κ (L n)) ∧
      ∀ x : Y → X, #Y ≤ ℵ₁ →
      ∃ (e : ℕ → Y → Set X) (r : ℕ → Y → Cardinal.{u}),
        (∀ n i, (r n i).IsRegular) ∧ (∀ n i, ℵ₁ < r n i) ∧ (∀ n i, r n i ≤ κ) ∧
        (∀ n i, x i ∈ e n i) ∧
        (∀ n i, ℵ₁ < #(e n i) → #(e (n+1) i) < #(e n i)) ∧
        ∀ n, HoldsRows (L n) (e n) (RowHistory r κ n) := by
  classical
  obtain ⟨a,hr,big,bound,children,width,shrink,cover⟩ := cell_descent size hk
  let Layers := {L : Set (Set (Set X)) // CellLayer κ L}
  let start : Layers := ⟨{{Set.univ}},by
    refine ⟨?_,?_⟩
    · rw [mk_singleton]
      exact one_lt_aleph0.le.trans (aleph0_lt_aleph_one.trans hk).le
    intro Q hQ
    rw [mem_singleton_iff] at hQ
    rw [hQ,mk_singleton]
    exact one_lt_aleph0.le.trans aleph0_lt_aleph_one.le⟩
  choose nxt ok step using fun L : Layers =>
    h.refine_cells (Y := Y) hk.le hr big width cover L.property
  let levels : ℕ → Layers := Nat.rec start (fun _ L => ⟨nxt L,ok L⟩)
  refine ⟨fun n => (levels n).val,fun n => (levels n).property,?_⟩
  intro x len
  -- Track the cells and the set of row requirements together.
  let State := (Y → Set X) × Set (Set Y)
  let valid (n : ℕ) (p : State) : Prop :=
    (∀ i, x i ∈ p.1 i) ∧ RowCofinal p.2 ∧ HoldsRows (levels n).val p.1 p.2
  have advance (n : ℕ) (p : State) : ∃ d : Y → Set X, valid n p →
      (∀ i, x i ∈ d i ∧ (ℵ₁ < #(p.1 i) → #(d i) < #(p.1 i))) ∧
      HoldsRows (levels (n+1)).val d (p.2 ∩ GoodRows (a ∘ p.1) κ) := by
    by_cases good : valid n p
    · obtain ⟨d,hit,rows⟩ := step (levels n) x len p.1 good.1 p.2 good.2.1 good.2.2
      refine ⟨d,fun _ => ⟨fun i => ?_,rows⟩⟩
      obtain ⟨hx,j,hj⟩ := hit i
      exact ⟨hx,(shrink _ j _ hj).2.2⟩
    exact ⟨p.1,fun h' => (good h').elim⟩
  choose d hd using advance
  let run : ℕ → State := Nat.rec (⟨fun _ => Set.univ,{v | v.Countable}⟩ : State)
    fun n p => (d n p,p.2 ∩ GoodRows (a ∘ p.1) κ)
  let r (n : ℕ) := a ∘ (run n).1
  have reg (n i) : (r n i).IsRegular := hr _
  have large (n i) : ℵ₁ < r n i := big _
  have records (n : ℕ) : (run n).2 = RowHistory r κ n := by
    induction n with
    | zero =>
      change {v : Set Y | v.Countable} = _
      simp [RowHistory]
    | succ n ih =>
      rw [rowHistory_succ,← ih]
  have good (n : ℕ) : valid n (run n) := by
    have cof : RowCofinal (run n).2 := by
      rw [records]
      exact h.row_history len reg large n
    induction n with
    | zero =>
      refine ⟨fun i => mem_univ _,cof,?_⟩
      intro v _
      refine ⟨{Set.univ},mem_singleton _,?_⟩
      rintro _ ⟨i,_,rfl⟩
      exact mem_singleton _
    | succ n ih =>
      have old : RowCofinal (run n).2 := by
        rw [records]
        exact h.row_history len reg large n
      obtain ⟨hit,rows⟩ := hd n (run n) (ih old)
      exact ⟨fun i => (hit i).1,cof,rows⟩
  refine ⟨fun n => (run n).1,r,reg,large,fun _ _ => bound _,
    fun n => (good n).1,fun n i => ((hd n _ (good n)).1 i).2,?_⟩
  intro n
  rw [← records]
  exact (good n).2.2

end InfinitaryCombinatorics.PCF
