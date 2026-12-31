import Formalizations.UniversalNull.GrovePoints
import Formalizations.UniversalNull.GroveNaturality

/-! Specializing to points that decide the tests on whole input keys
suffices to compare continuous real-valued names. -/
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
variable (hi : Function.Injective f)

open Birth
variable {F : Type} [Fintype F] {ν : Measure Input} {c : F → Cell}
    (s : Installed (Point T) ν c)

variable {I J : Type} [Fintype I] [Fintype J]

def Resolved (x : Grove f) (t : J → Label (Point T)) : Prop :=
  ∀ j y, seen x.tree y (t j) ∨ seen x.tree y ⟨(t j).valᶜ,(t j).property.compl⟩

theorem arranged_resolved (x : Grove f) (z : FibrePoint f F) (e : x.root = z.root)
    {t : J → Label (Point T)} (h : Resolved f x t) :
    Resolved f (arranged f s x z e) t := by
  intro j y
  change seen (s.w x.tree z.slot) y _ ∨ seen (s.w x.tree z.slot) y _
  by_cases a : y ∈ support c
  · obtain ⟨i,m⟩ := mem_iUnion.mp a
    rw [s.pin_read _ _ i _ m,s.pin_read _ _ i _ m]
    exact Classical.em _
  obtain ⟨v,rfl⟩ := (show y ∈ range (rekey s.d) by rw [rekey_range,s.cover]; exact a)
  rw [s.rest_read,s.rest_read]
  exact h j v

theorem paired_values (t : J → Label (Point T))
    {u v : Point (pinnedGrove f F) → ℝ≥0∞}
    (cu : Continuous u) (cv : Continuous v)
    (same : ∀ (x : Grove f) (z : FibrePoint f F), x.root = z.root → Resolved f x t →
      ∀ w : Point (pinnedGrove f F),
      AtCat x (stonePull (groveCol f hi F).left.toBoundedLatticeHom w) →
      AtCat z (stonePull (groveCol f hi F).right.toBoundedLatticeHom w) → u w = v w) :
    u = v := by
  funext y
  by_contra no
  have op : IsOpen {w | u w ≠ v w} := (isClosed_eq cu cv).isOpen_compl
  obtain ⟨a,ha,l⟩ := op y no
  have n : a ≠ ⊥ := by
    rintro rfl
    simp [traceSet] at ha
  obtain ⟨b,d,m,k⟩ := (groveCol f hi F).dense _ n
  obtain ⟨U,hU,rfl⟩ := region_rep b
  obtain ⟨V,hV,rfl⟩ := region_rep d
  obtain ⟨x,hx,z,hz,e⟩ := (grove_rectangle f hi hU hV).mp m
  let tc : J → Label (Point T) := fun j => ⟨(t j).valᶜ,(t j).property.compl⟩
  obtain ⟨x',hx',e',q⟩ := fibre_decides f (Sum.elim t tc) hU x hx
  obtain ⟨w,p,r⟩ := pair_specialize f hi x' z (e'.trans e)
  have hw : w ∈ traceSet a := by
    apply (trace_le _ _).mpr k
    rw [trace_inf]
    exact ⟨p hU hx',r hV hz⟩
  apply l hw
  refine same x' z (e'.trans e) ?_ w p r
  intro j b
  exact (Classical.em (x'.tree.val b ∈ (t j).val)).imp
    (q (.inl j) b).mpr (q (.inr j) b).mpr

theorem FibreRow.block_closed (p : FibreRow R T I) : IsClosed (p.block f) := by
  have eq : p.block f = (FibrePoint.root ⁻¹' traceSet p.root) ∩
      ⋂ i, (fun z => z.slot i) ⁻¹' (p.slot i).val := by
    ext z
    rw [mem_inter_iff,mem_iInter]
    rfl
  rw [eq]
  exact ((stoneLabel p.root).property.1.preimage (FibrePoint.root_cont f)).inter
    (isClosed_iInter fun i => (p.slot i).property.1.preimage (FibrePoint.slot_cont f i))

theorem AtCat.pinned (d : I ↪ F) (p : FibreRow R T I) {z : FibrePoint f F}
    {w : Point (TupleBA f F)} (h : AtCat z w) :
    w (tupleMap f d (p.val f)) ↔ p.holds f (FibrePoint.pick f d z) := by
  rw [p.push_val f d,← p.pick_holds f d]
  exact h.clopen ⟨(p.push d).block_closed f,(p.push d).block_open f⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
