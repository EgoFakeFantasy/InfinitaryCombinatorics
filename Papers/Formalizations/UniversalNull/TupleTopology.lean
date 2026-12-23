import Formalizations.UniversalNull.GroveCompatibility
import Formalizations.UniversalNull.RowInjections

/-! The compact spaces of tuples in one fibre, including an explicit
root coordinate for the empty product. Their category algebras will
present the finite relative forcing products. -/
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


def FibreRow.block (p : FibreRow R T I) := {z : FibrePoint f I | p.holds f z}

instance tupleTopology : TopologicalSpace (FibrePoint f I) where
  IsOpen U := ∀ x ∈ U, ∃ q, x ∈ FibreRow.block f q ∧ FibreRow.block f q ⊆ U
  isOpen_univ x _ := ⟨⟨⊤,fun _ => allLabels _⟩,⟨by simp,fun _ => trivial⟩,subset_univ _⟩
  isOpen_inter _ _ h k x hx := by
    obtain ⟨p,⟨a,b⟩,l⟩ := h x hx.1
    obtain ⟨q,⟨u,v⟩,m⟩ := k x hx.2
    let r : FibreRow R T I := ⟨p.root ⊓ q.root,
      fun i => ⟨_,(p.slot i).property.inter (q.slot i).property⟩⟩
    refine ⟨r,⟨by simp [r,a,u],fun i => ⟨b i,v i⟩⟩,?_⟩
    rintro z ⟨c,d⟩
    have e : z.root p.root ∧ z.root q.root := by simpa [r] using c
    exact ⟨l ⟨e.1,fun i => (d i).1⟩,m ⟨e.2,fun i => (d i).2⟩⟩
  isOpen_sUnion _ h x hx := by
    obtain ⟨V,hv,hV⟩ := mem_sUnion.mp hx
    obtain ⟨p,hp,s⟩ := h V hv x hV
    exact ⟨p,hp,s.trans (subset_sUnion_of_mem hv)⟩

instance tupleMeas : MeasurableSpace (FibrePoint f I) := borel _
instance tupleBorel : BorelSpace (FibrePoint f I) := ⟨rfl⟩

theorem FibreRow.block_open (p : FibreRow R T I) : IsOpen (p.block f) :=
  fun _ h => ⟨p,h,Subset.rfl⟩

theorem FibrePoint.root_cont : Continuous (FibrePoint.root (f := f) (I := I)) := by
  apply continuous_def.mpr
  intro U h x hx
  obtain ⟨r,k,l⟩ := h _ hx
  exact ⟨⟨r,fun _ => allLabels _⟩,⟨k,fun _ => trivial⟩,fun _ m => l m.1⟩

theorem FibrePoint.slot_cont (i : I) :
    Continuous (fun z : FibrePoint f I => z.slot i) := by
  classical
  apply continuous_def.mpr
  intro U h x hx
  obtain ⟨t,k,l⟩ := h _ hx
  let p : FibreRow R T I := ⟨⊤,fun j => if j = i then stoneLabel t else allLabels _⟩
  refine ⟨p,⟨by simp [p],fun j => ?_⟩,?_⟩
  · by_cases e : j = i
    · subst j; simpa [p] using (show x.slot i ∈ (stoneLabel t).val from k)
    simp [p,e,allLabels]
  intro z m
  apply l
  change z.slot i ∈ (stoneLabel t).val
  simpa [p] using m.2 i

def FibrePoint.raw (z : FibrePoint f I) := (z.root,z.slot)

theorem FibrePoint.raw_inj : Function.Injective (FibrePoint.raw f (I := I)) := by
  rintro ⟨x,y,_⟩ ⟨z,w,_⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (x,y) = (z,w) from h)
  rfl

instance tupleT2 : T2Space (FibrePoint f I) :=
  T2Space.of_injective_continuous (FibrePoint.raw_inj f)
    ((FibrePoint.root_cont f).prodMk (continuous_pi (FibrePoint.slot_cont f)))

variable [Fintype I]

theorem FibrePoint.cont {X : Type u} [TopologicalSpace X] {v : X → FibrePoint f I}
    (r : Continuous (fun x => (v x).root))
    (a : ∀ i, Continuous (fun x => (v x).slot i)) : Continuous v := by
  apply continuous_def.mpr
  intro U h
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨p,k,l⟩ := h (v x) hx
  have op : IsOpen (v ⁻¹' p.block f) := by
    have e : v ⁻¹' p.block f = (fun y => (v y).root) ⁻¹' traceSet p.root ∩
        ⋂ i, (fun y => (v y).slot i) ⁻¹' (p.slot i).val := by
      ext y
      rw [mem_inter_iff,mem_iInter]
      rfl
    rw [e]
    exact ((trace_open _).preimage r).inter
      (isOpen_iInter_of_finite fun i => (p.slot i).property.2.preimage (a i))
  exact ⟨_,preimage_mono l,op,k⟩

instance tupleCompact : CompactSpace (FibrePoint f I) := by
  let Z := {p : Point R × (I → Point T) | ∀ i, rootOf f (p.2 i) = p.1}
  have c : IsClosed Z := by
    have e : Z = ⋂ i, {p : Point R × (I → Point T) | rootOf f (p.2 i) = p.1} :=
      by ext p; rw [mem_iInter]; rfl
    rw [e]
    exact isClosed_iInter fun i => isClosed_eq
      ((rootOf_cont f).comp ((continuous_apply i).comp continuous_snd)) continuous_fst
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp c.isCompact
  let v : Z → FibrePoint f I := fun z => ⟨z.val.1,z.val.2,z.property⟩
  have cv : Continuous v := FibrePoint.cont f
    (continuous_fst.comp continuous_subtype_val) (fun i =>
      (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
  exact Function.Surjective.compactSpace cv (fun x => ⟨⟨(x.root,x.slot),x.agree⟩,rfl⟩)

abbrev TupleBA (f : CompleteLatticeHom R T) (I : Type) := CatBA (FibrePoint f I)

def FibreRow.val (p : FibreRow R T I) : TupleBA f I := region (p.block_open f)

theorem tuple_span : ∀ x, spanned (FibreRow.val (I := I) f) x := by
  apply span_of_dense
  intro v n
  obtain ⟨U,h,⟨x,hx⟩,rfl⟩ := region_dense v n
  obtain ⟨p,k,l⟩ := h x hx
  exact ⟨p,(region_ne _).mpr ⟨_,k⟩,region_mono _ _ l⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
