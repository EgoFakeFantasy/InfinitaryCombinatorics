import Formalizations.UniversalNull.GroveReading

/-! Simultaneous readings use a single prefix point. Positive intersection
is equivalent to an actual compatible assignment of the labels. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)

variable {I J K : Type}

variable (hi : Function.Injective f) {c : I → Cell}

include hi in
theorem Grove.draw (z : FibrePoint f I) (hc : Apart c) :
    ∃ x : Grove f, x.root = z.root ∧ ∀ i y, y ∈ cyl (c i) → x.tree.val y = z.slot i := by
  obtain ⟨t,k⟩ := rootOf_onto f hi z.root
  have ex (y : Input) : ∃ w, rootOf f w = z.root ∧ ∀ i, y ∈ cyl (c i) → w = z.slot i := by
    by_cases h : ∃ i, y ∈ cyl (c i)
    · obtain ⟨i,h⟩ := h
      refine ⟨_,z.agree i,fun j hj => congrArg z.slot ?_⟩
      exact Classical.byContradiction fun ne => disjoint_left.mp (hc ne) h hj
    exact ⟨t,k,fun i a => (h ⟨i,a⟩).elim⟩
  choose w hw e using ex
  exact ⟨⟨_,⟨w⟩,hw⟩,rfl,fun i y a => e y i a⟩

def Grove.gather (x : Grove f) (w : I → Input) : FibrePoint f I :=
  ⟨x.root,x.tree.val ∘ w,fun i => x.agree _⟩

variable (p q : FibreRow R T I)

theorem FibreRow.from_read {x : Grove f} {w : I → Input} (h : (x,w) ∈ p.readSet f) :
    p.holds f (Grove.gather f x w) := by
  refine ⟨h.1,fun i => ?_⟩
  obtain ⟨c,e,k⟩ := h.2 i
  exact k _ e

def FibreRow.gate (c : I → Cell) : Set (Grove f) :=
  {x | x.root p.root ∧ x.tree ∈ labels p.slot c}

theorem FibreRow.gate_read (x : Grove f) (h : x ∈ p.gate f c)
    (y : I → Input) (hy : y ∈ rectangle c) : (x,y) ∈ p.readSet f :=
  ⟨h.1,fun i => ⟨c i,hy i (mem_univ _),mem_iInter.mp h.2 i⟩⟩

variable [Fintype I]

theorem FibreRow.gate_open : IsOpen (p.gate f c) :=
  ((trace_open p.root).preimage Grove.root_cont).inter
    ((isOpen_iInter_of_finite (fun i => mark_open (p.slot i) (c i))).preimage Grove.tree_cont)


variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


include hi hb ha in
theorem sample_pairs :
    p.sample f (inputs b a I) ⊓ q.sample f (inputs b a I) ≠ ⊥ ↔
      ∃ z : FibrePoint f I, p.holds f z ∧ q.holds f z := by
  rw [FibreRow.sample,FibreRow.sample,← catJoint_inter]
  constructor
  · intro h
    by_contra no
    apply h
    apply catJoint_empty
    rintro ⟨x,y⟩ ⟨u,v⟩
    exact no ⟨_,p.from_read f u,q.from_read f v⟩
  rintro ⟨z,h,k⟩ e
  obtain ⟨d,hd,_⟩ := prescribed (fun _ : I => 0)
  obtain ⟨x,hx,eq⟩ := Grove.draw f hi z hd
  have op : IsOpen (p.gate f d ∩ q.gate f d) := (p.gate_open f).inter (q.gate_open f)
  have pos : (p.gate f d ∩ q.gate f d).Nonempty :=
    ⟨x,⟨by rw [hx]; exact h.1,mem_iInter.mpr fun i y m => by rw [eq i y m]; exact h.2 i⟩,
      ⟨by rw [hx]; exact k.1,mem_iInter.mpr fun i y m => by rw [eq i y m]; exact k.2 i⟩⟩
  have off : ∀ᶠ x in residual (Grove f), ∀ᵐ y ∂inputs b a I,
      (x,y) ∉ p.readSet f ∩ q.readSet f := by
    have l := congrArg (sections (inputs b a I) (Grove f)) e
    rw [joint_val,BotHomClass.map_bot] at l
    exact eventually_curry_iff.mp ((event_le _ (ht := MeasurableSet.empty)).mp l.le)
  obtain ⟨w,⟨u,v⟩,m⟩ := (dense_of_mem_residual off).inter_open_nonempty _ op pos
  apply (rectangle_pos b a hb ha d).ne'
  apply (measureReal_eq_zero_iff).mpr
  apply compl_mem_ae_iff.mp
  filter_upwards [m] with y hy
  intro l
  exact hy ⟨p.gate_read f w u y l,q.gate_read f w v y l⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
