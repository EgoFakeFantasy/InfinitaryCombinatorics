import Formalizations.UniversalNull.RekeyDensity
import Formalizations.UniversalNull.TableInstallation

/-! Keep a positive piece of the new joint event outside the next table.
Removing a single small cylinder leaves a nonempty prescribed region. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

def Region (L : Set Input) : Prop :=
  L.Nonempty ∧ ∃ n : ℕ, ∃ c : Fin n → Cell, L = support c

theorem region_of_support {ι : Type*} [Fintype ι] (c : ι → Cell) (ne : (support c).Nonempty) :
    Region (support c) := by
  let e := Fintype.equivFin ι
  exact ⟨ne,_,c ∘ e.symm,(e.symm.surjective.iUnion_comp (fun i => cyl (c i))).symm⟩

theorem Region.meas {L : Set Input} (h : Region L) : MeasurableSet L := by
  obtain ⟨_,n,c,rfl⟩ := h
  exact MeasurableSet.iUnion (fun i => cyl_measurable (c i))

theorem Region.remove {ι : Type*} [Fintype ι] {c : ι → Cell}
    (hc : Apart c) (i : ι) (ne : (support c \ cyl (c i)).Nonempty) :
    Region (support c \ cyl (c i)) := by
  classical
  let d : {j // j ≠ i} → Cell := fun j => c j.val
  have eq : support c \ cyl (c i) = support d := by
    ext w
    constructor
    · rintro ⟨hw,no⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨⟨j,fun h => no (h ▸ hj)⟩,hj⟩
    intro hw
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    exact ⟨mem_iUnion.mpr ⟨j.val,hj⟩,Set.disjoint_left.mp (hc j.property) hj⟩
  rw [eq] at ne ⊢
  exact region_of_support d ne

variable {A : Type u} [CompleteBooleanAlgebra A]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem reserve {ι : Type*} [Countable ι] [Nonempty ι] (b : Rand μ A) (nb : b ≠ ⊥)
    (L : Set Ω) (mL : MeasurableSet L) (c : ι → Set Ω) (mc : ∀ i, MeasurableSet (c i))
    (cov : L ⊆ ⋃ i, c i) :
    ∃ i, b ⊓ test μ A (L \ c i)ᶜ ≠ ⊥ := by
  by_contra! no
  obtain ⟨E,m,rfl⟩ := event_rep _ b
  have off (i) : ∀ᶠ p in order μ A, p ∈ E → p.2 ∈ L \ c i := by
    have le : event _ E m ≤ (test μ A (L \ c i)ᶜ)ᶜ :=
      le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (no i))
    rw [test_eq _ _ (mL.diff (mc i)).compl] at le
    exact ((event_le _ (ht := (measurable_snd (mL.diff (mc i)).compl).compl)).mp le).mono
      fun _ h k => not_not.mp (h k)
  apply nb
  apply bot_unique
  apply (event_le _ (ht := MeasurableSet.empty)).mpr
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  filter_upwards [eventually_countable_forall.mpr off] with p h
  intro he
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cov (h i₀ he).1)
  exact ((h i he).2 hi).elim


theorem event_piece [IsProbabilityMeasure μ] (Q : Law μ A)
    {E : Set (Point A × Ω)} (m : MeasurableSet E) {J : Set Ω} (mJ : MeasurableSet J)
    (ne : event (order μ A) E m ⊓ test μ A J ≠ ⊥) :
    ∃ a : A, a ≠ ⊥ ∧ ∃ ε : ℝ≥0∞, 0 < ε ∧
      ∀ᶠ y in residual (Point A), y a → ε ≤ μ (fibre E y ∩ J) := by
  let v := event (order μ A) E m ⊓ test μ A J
  have n : Q.proj v ≠ ⊥ := by
    intro e
    exact ne (bot_unique ((Q.adj.le_u_l v).trans_eq (by rw [e,BotHomClass.map_bot])))
  obtain ⟨a,na,_,ε,pos,_,lb⟩ :=
    positive_piece (Q.cont v) (Q.strict.support v) _ n le_rfl
  refine ⟨a,na,ε,pos,?_⟩
  filter_upwards [Q.mass _ (m.inter (measurable_snd mJ))] with y hy
  intro ya
  apply (lb y ya).trans_eq
  unfold v
  rw [test_eq _ _ mJ]
  exact hy

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

include hb ha in
theorem thin_region (v : Rand (law b a) A) (ne : v ≠ ⊥) {L : Set Input} (reg : Region L)
    {ε : ℝ≥0∞} (pos : 0 < ε) :
    ∃ K, Region K ∧ K ⊆ L ∧ law b a (L \ K) < ε ∧ v ⊓ test (law b a) A Kᶜ ≠ ⊥ := by
  have ml := reg.meas
  obtain ⟨nl,n,r,rfl⟩ := reg
  have pL : 0 < law b a (support r) := by
    obtain ⟨_,hx⟩ := nl
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have p : 0 < law b a (cyl (r i)) :=
      pos_iff_ne_zero.mpr fun h => (mass_pos b a hb ha (r i)).ne' ((measureReal_eq_zero_iff).mpr h)
    exact p.trans_le (measure_mono (subset_iUnion (fun j => cyl (r j)) i))
  obtain ⟨m,c,_,hm,hc,eq,mesh,_⟩ :=
    fine_table b a hb r nl (Box.full (Z := Unit)) (lt_min pos pL)
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨i,off⟩ := reserve v ne _ ml (fun i => cyl (c i)) (fun i => cyl_measurable _)
    (show support r ⊆ support c from eq.ge)
  have nz : (support r \ cyl (c i)).Nonempty := by
    by_contra no
    have sub : support r ⊆ cyl (c i) := fun y hy => by_contra fun k => no ⟨y,hy,k⟩
    exact (lt_of_lt_of_le (mesh i) (min_le_right _ _)).not_ge (measure_mono sub)
  refine ⟨_,?_,sdiff_subset,?_,off⟩
  · rw [← eq] at nz ⊢
    exact Region.remove hc i nz
  apply lt_of_le_of_lt (measure_mono _) ((mesh i).trans_le (min_le_left _ _))
  exact fun y h => by_contra fun k => h.2 ⟨h.1,k⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
