import Formalizations.UniversalNull.PrefixForest
import Formalizations.UniversalNull.CategoryEvent
import Formalizations.UniversalNull.ForestStrictCharge

/-! The prefix projection on open forests and its complete embedding. -/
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

section
variable {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]

theorem rows_finite (q : Box Z) : (range q.row).Finite := by
  have fin := (finite_range (fun i : Grid q.width q.depth => q.row (cellAt i))).insert univ
  apply fin.subset
  rintro _ ⟨y,rfl⟩
  by_cases h : y.1 < q.width
  · let i : Grid q.width q.depth := (⟨y.1,h⟩,(code q.depth y).2)
    exact Or.inr ⟨i,q.const _ _ (put_mem (⟨q.depth,y.1,(code q.depth y).2⟩ : Cell) _)⟩
  exact Or.inl (q.away y (le_of_not_gt h))

def forestMap (v : Z → W) (x : World Z) : World W := ⟨v ∘ x.val⟩

def boxBack (v : Z → W) (c : Continuous v) (q : Box W) : Box Z where
  row y := v ⁻¹' q.row y
  cl y := (q.cl y).preimage c
  width := q.width
  depth := q.depth
  away y h := by rw [q.away y h,preimage_univ]
  const y z e := by rw [q.const y z e]

theorem forestMap_cont (v : Z → W) (c : Continuous v) : Continuous (forestMap v) := by
  apply continuous_def.mpr
  intro U h x hx
  obtain ⟨q,k,l⟩ := h _ hx
  exact ⟨boxBack v c q,k,fun z a => l (show forestMap v z ∈ q.region from a)⟩
end

variable (hi : Function.Injective f)

theorem Grove.root_surj (hi : Function.Injective f) :
    Function.Surjective (Grove.root (f := f)) := by
  intro x
  obtain ⟨z,e⟩ := rootOf_onto f hi x
  exact ⟨⟨x,⟨fun _ => z⟩,fun _ => e⟩,rfl⟩

theorem Grove.root_image (r : R) (q : Box (Point T)) :
    Grove.root '' (Grove.patch (f := f) r q) =
      traceSet r ∩ ⋂ u : range q.row, rootOf f '' u.val := by
  ext x
  constructor
  · rintro ⟨z,⟨a,h⟩,rfl⟩
    refine ⟨a,mem_iInter.mpr ?_⟩
    rintro ⟨_,y,rfl⟩
    exact ⟨_,h y,z.agree _⟩
  rintro ⟨a,h⟩
  choose z hz eq using fun y => mem_iInter.mp h (⟨q.row y,mem_range_self _⟩ : range q.row)
  exact ⟨⟨x,⟨z⟩,eq⟩,⟨a,hz⟩,rfl⟩

theorem Grove.root_open : IsOpenMap (Grove.root (f := f)) := by
  intro U h
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨r,q,k,l⟩ := h _ hz
  refine ⟨_,image_mono l,?_,mem_image_of_mem _ k⟩
  letI : Finite (range q.row) := (rows_finite q).to_subtype
  rw [Grove.root_image]
  refine (trace_open r).inter (isOpen_iInter_of_finite ?_)
  rintro ⟨_,y,rfl⟩
  exact rootOf_open f _ (q.cl y).2

def Grove.down : OpenArrow (Grove f) (Point R) :=
  ⟨Grove.root,Grove.root_cont,Grove.root_open f⟩

abbrev GroveBA (f : CompleteLatticeHom R T) := CatBA (Grove f)

def catStone (R : Type u) [CompleteBooleanAlgebra R] : R ≃o CatBA (Point R) :=
  (stoneTruth R).trans (catIso _).symm

def Grove.base : CompleteLatticeHom R (GroveBA f) :=
  (Grove.down f).up.comp (CompleteLatticeHom.OrderIso.toCompleteLatticeHom (catStone R))

theorem Grove.base_eq (r : R) :
    Grove.base f r = region ((trace_open r).preimage (Grove.root_cont (f := f))) := rfl

theorem Grove.base_inj (hi : Function.Injective f) : Function.Injective (Grove.base f) :=
  ((Grove.down f).inj (Grove.root_surj f hi)).comp (catStone R).injective

theorem Grove.base_project {U : Set (Grove f)} (h : IsOpen U) :
    catStone R (project (Grove.base f) (region h)) = region (Grove.root_open f _ h) := by
  have eq (v : CatBA (Point R)) :
      catStone R (project (Grove.base f) (region h)) ≤ v ↔
        region (Grove.root_open f _ h) ≤ v := by
    rw [← OrderIso.le_symm_apply,project_le]
    change region h ≤ (Grove.down f).back (catStone R ((catStone R).symm v)) ↔ _
    rw [OrderIso.apply_symm_apply]
    exact ((Grove.down f).adj_open h v).symm
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
