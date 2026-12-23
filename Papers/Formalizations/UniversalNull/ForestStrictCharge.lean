import Formalizations.UniversalNull.RowProbability
import Formalizations.UniversalNull.IndependentCharge

/-! A strictly positive finitely additive probability on the full
forest completion, obtained by mixing the finite width/depth grids. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

theorem open_filter (w : World Z) :
    ∃ x : Point (ForestBA Z), ∀ p : OpenPos Z, w ∈ p.val → x (cone p) := by
  let D := {p : OpenPos Z // w ∈ p.val}
  obtain ⟨x,h⟩ := extend_demands (fun p : D => cone p.val) (fun _ => (⊤ : Prop))
    ⟨⟨⟨univ,isOpen_univ,⟨w,trivial⟩⟩,trivial⟩,rfl⟩ (fun p e => (cone_pos p.val e).elim) (by
      intro p q
      have mem : w ∈ p.val.val ∩ q.val.val := ⟨p.property,q.property⟩
      refine ⟨⟨⟨_,p.val.property.1.inter q.val.property.1,⟨w,mem⟩⟩,mem⟩,?_,le_top⟩
      exact le_inf (cone_mono inter_subset_left) (cone_mono inter_subset_right))
  exact ⟨x,fun p hp => h ⟨p,hp⟩ trivial⟩

abbrev Grid (m n : ℕ) := Fin m × (Fin n → Bool)

def gridPoint (z : Z) (m n : ℕ) (t : Grid m n → Z) : World Z :=
  ⟨fun y => if h : y.1 < m then t (⟨y.1,h⟩,(code n y).2) else z⟩

def cellAt {m n : ℕ} (i : Grid m n) := put (⟨n,i.1.val,i.2⟩ : Cell) (fun _ => false)

theorem grid_inside (z : Z) (q : Box Z) (w : World Z) (hw : w ∈ q.region) :
    ∃ p : Rows Z (Grid q.width q.depth), ∀ t, (∀ i, t i ∈ (p.val i).val) →
      gridPoint z q.width q.depth t ∈ q.region := by
  refine ⟨⟨fun i => ⟨_,q.cl (cellAt i)⟩,fun i => ⟨_,hw _⟩⟩,?_⟩
  intro t ht y
  change (if h : y.1 < q.width then t (⟨y.1,h⟩,(code q.depth y).2) else z) ∈ q.row y
  split
  · rename_i h
    let i : Grid q.width q.depth := (⟨y.1,h⟩,(code q.depth y).2)
    have e : code q.depth (cellAt i) = code q.depth y :=
      put_mem (⟨q.depth,y.1,(code q.depth y).2⟩ : Cell) _
    rw [← q.const _ _ e]
    exact ht i
  rename_i h
  rw [q.away y (le_of_not_gt h)]
  exact mem_univ _

variable {T : Type u} [CompleteBooleanAlgebra T] [Nonempty (Point T)]
    {p : T → ℝ≥0∞}

theorem forest_probability (hp : Charge p) (pos : ∀ t, t ≠ ⊥ → 0 < p t) :
    ∃ q : ForestBA (Point T) → ℝ≥0∞, Charge q ∧ ∀ x, x ≠ ⊥ → 0 < q x := by
  choose x spec using fun w : World (Point T) => open_filter w
  let z := Classical.arbitrary (Point T)
  choose u h low using fun k : ℕ × ℕ => box_charge hp pos (x ∘ gridPoint z k.1 k.2)
  obtain ⟨w,hw,hs⟩ := countable_weights (ℕ × ℕ)
  refine ⟨_,SamplerState.mix w hs u h,?_⟩
  intro a ne
  obtain ⟨_,⟨b,rfl⟩,le⟩ := cone_dense.2 _ ne
  obtain ⟨_,⟨q,rfl,v,hv⟩,sub⟩ := basic_dense _ b.property.1 b.property.2
  obtain ⟨r,t⟩ := grid_inside z q v hv
  apply (SamplerState.mix_positive w hw u a).mpr
  refine ⟨(q.width,q.depth),low _ r _ ?_⟩
  intro y hy
  exact (trace_le _ _).mpr le (spec _ b (sub (t y hy)))

theorem mounted_probability (hp : Charge p) (pos : ∀ t, t ≠ ⊥ → 0 < p t)
    (I : Type) [Fintype I] :
    ∃ q : MountBA (Point T) I → ℝ≥0∞, Charge q ∧ ∀ x, x ≠ ⊥ → 0 < q x := by
  obtain ⟨u,h,up⟩ := forest_probability hp pos
  obtain ⟨w,k,wp⟩ := row_probability hp pos I
  let d := mounted_free (Point T) I
  obtain ⟨q,hq,eq⟩ := h.independent k (groundCol (Point T) I).toBoundedLatticeHom
    (labelCol (Point T) I).toBoundedLatticeHom (fun y t => (d.zero y t).mp)
  refine ⟨q,hq,?_⟩
  intro x nx
  obtain ⟨y,t,n,l⟩ := d.dense x nx
  obtain ⟨ny,nt⟩ := not_or.mp (mt (d.zero y t).mpr n)
  exact (ENNReal.mul_pos_iff.mpr ⟨up y ny,wp t nt⟩).trans_le
    ((eq y t).ge.trans (hq.mono l))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
