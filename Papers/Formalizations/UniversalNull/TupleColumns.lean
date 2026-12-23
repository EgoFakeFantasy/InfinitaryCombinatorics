import Formalizations.UniversalNull.TupleTopology

/-! Forcing projections of the finite relative powers, also when a
coordinate is omitted. Images of nonempty rectangles retain their exact
prefix support. -/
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

variable [Fintype I] [Fintype J] [Fintype K]

theorem FibrePoint.root_image (p : FibreRow R T I) :
    FibrePoint.root '' p.block f =
      traceSet p.root ∩ ⋂ i, rootOf f '' (p.slot i).val := by
  ext r
  constructor
  · rintro ⟨z,⟨h,k⟩,rfl⟩
    exact ⟨h,mem_iInter.mpr fun i => ⟨z.slot i,k i,z.agree i⟩⟩
  rintro ⟨h,k⟩
  choose z hz e using fun i => mem_iInter.mp k i
  exact ⟨⟨r,z,e⟩,⟨h,hz⟩,rfl⟩

theorem FibrePoint.root_open : IsOpenMap (FibrePoint.root (f := f) (I := I)) := by
  intro U h
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨p,k,l⟩ := h x hx
  refine ⟨_,image_mono l,?_,mem_image_of_mem _ k⟩
  rw [FibrePoint.root_image]
  exact (trace_open _).inter (isOpen_iInter_of_finite fun i => rootOf_open f _ (p.slot i).property.2)

def FibrePoint.down (I : Type) [Fintype I] : OpenArrow (FibrePoint f I) (Point R) :=
  ⟨FibrePoint.root,FibrePoint.root_cont f,FibrePoint.root_open f⟩

def tupleBase (I : Type) [Fintype I] : CompleteLatticeHom R (TupleBA f I) :=
  (FibrePoint.down f I).up.comp (CompleteLatticeHom.OrderIso.toCompleteLatticeHom (catStone R))

theorem tupleBase_inj (hi : Function.Injective f) (I : Type) [Fintype I] :
    Function.Injective (tupleBase f I) := by
  have onto : Function.Surjective (FibrePoint.down f I).map := by
    intro r
    obtain ⟨z,hz⟩ := rootOf_onto f hi r
    exact ⟨⟨r,fun _ => z,fun _ => hz⟩,rfl⟩
  exact ((FibrePoint.down f I).inj onto).comp (catStone R).injective

theorem tuple_project {U : Set (FibrePoint f I)} (h : IsOpen U) :
    catStone R (project (tupleBase f I) (region h)) = region (FibrePoint.root_open f U h) := by
  have eq (v : CatBA (Point R)) :
      catStone R (project (tupleBase f I) (region h)) ≤ v ↔
        region (FibrePoint.root_open f U h) ≤ v := by
    rw [← OrderIso.le_symm_apply,project_le]
    change region h ≤ (FibrePoint.down f I).back (catStone R ((catStone R).symm v)) ↔ _
    rw [OrderIso.apply_symm_apply]
    exact ((FibrePoint.down f I).adj_open h v).symm
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

def FibrePoint.pick (d : I ↪ J) (x : FibrePoint f J) : FibrePoint f I :=
  ⟨x.root,x.slot ∘ d,fun i => x.agree (d i)⟩

theorem FibrePoint.pick_cont (d : I ↪ J) : Continuous (FibrePoint.pick f d) :=
  FibrePoint.cont f (FibrePoint.root_cont f) (fun i => FibrePoint.slot_cont f (d i))

theorem FibrePoint.fill (d : I ↪ J) (x : FibrePoint f I) (p : J → Label (Point T))
    (h : ∀ i, x.slot i ∈ (p (d i)).val)
    (e : ∀ j, x.root ∈ rootOf f '' (p j).val) :
    ∃ z, FibrePoint.pick f d z = x ∧ ∀ j, z.slot j ∈ (p j).val := by
  have ex (j) : ∃ w, rootOf f w = x.root ∧ w ∈ (p j).val ∧
      ∀ i, d i = j → w = x.slot i := by
    by_cases m : j ∈ range d
    · obtain ⟨i,rfl⟩ := m
      exact ⟨_,x.agree i,h i,fun i' eq => congrArg x.slot (d.injective eq.symm)⟩
    obtain ⟨w,a,b⟩ := e j
    exact ⟨w,b,a,fun i eq => (m ⟨i,eq⟩).elim⟩
  choose w a b k using ex
  refine ⟨⟨_,w,a⟩,FibrePoint.raw_inj f ?_,b⟩
  exact Prod.ext rfl (funext fun i => k (d i) i rfl)

theorem FibrePoint.pick_open (d : I ↪ J) : IsOpenMap (FibrePoint.pick f d) := by
  intro U h
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨p,k,l⟩ := h x hx
  let q : FibreRow R T I := ⟨p.root,p.slot ∘ d⟩
  have op := (q.block_open f).inter
    ((FibrePoint.root_open f _ (p.block_open f)).preimage (FibrePoint.root_cont f))
  refine ⟨_,?_,op,⟨k.1,fun i => k.2 _⟩,x,k,rfl⟩
  rintro z ⟨a,b⟩
  have m : z.root ∈ FibrePoint.root '' p.block f := b
  rw [FibrePoint.root_image] at m
  obtain ⟨w,rfl,t⟩ := FibrePoint.fill f d z p.slot a.2 (mem_iInter.mp m.2)
  exact ⟨w,l ⟨a.1,t⟩,rfl⟩

def FibrePoint.pickArrow (d : I ↪ J) : OpenArrow (FibrePoint f J) (FibrePoint f I) :=
  ⟨FibrePoint.pick f d,FibrePoint.pick_cont f d,FibrePoint.pick_open f d⟩

def tupleMap (d : I ↪ J) := (FibrePoint.pickArrow f d).up

theorem tupleMap_inj (hi : Function.Injective f) (d : I ↪ J) :
    Function.Injective (tupleMap f d) := by
  apply OpenArrow.inj
  intro x
  obtain ⟨w,hw⟩ := rootOf_onto f hi x.root
  obtain ⟨z,e,_⟩ := FibrePoint.fill f d x (fun _ => allLabels _) (fun _ => trivial)
    (fun _ => ⟨w,trivial,hw⟩)
  exact ⟨z,e⟩

theorem tupleMap_self (x : TupleBA f I) :
    tupleMap f (Function.Embedding.refl I) x = x := by
  obtain ⟨_,h,rfl⟩ := region_rep x
  rfl

theorem tupleMap_comp (d : I ↪ J) (e : J ↪ K) :
    tupleMap f (d.trans e) = (tupleMap f e).comp (tupleMap f d) :=
  (FibrePoint.pickArrow f e).comp (FibrePoint.pickArrow f d)
    (FibrePoint.pickArrow f (d.trans e)) (fun _ => rfl)

theorem tupleMap_base (d : I ↪ J) (r : R) :
    tupleMap f d (tupleBase f I r) = tupleBase f J r := rfl


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
