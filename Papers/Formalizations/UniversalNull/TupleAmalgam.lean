import Formalizations.UniversalNull.TupleSingle
import Formalizations.UniversalNull.ProductReading

/-! Concatenation of two finite tuples presents the completed relative
product over the prefix. The coordinates in either tuple need not be
generic over the other at a preselected point. -/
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

variable [Fintype I] [Fintype J]


theorem FibrePoint.combine (x : FibrePoint f I) (y : FibrePoint f J) (e : x.root = y.root) :
    ∃ z, FibrePoint.pick f (inLeft I J) z = x ∧ FibrePoint.pick f (inRight I J) z = y := by
  let z : FibrePoint f (I ⊕ J) := ⟨x.root,Sum.elim x.slot y.slot,by
    rintro (i|j)
    · exact x.agree i
    exact (y.agree j).trans e.symm⟩
  exact ⟨z,rfl,FibrePoint.raw_inj f (Prod.ext e rfl)⟩

theorem tuple_zero (x : TupleBA f I) (y : TupleBA f J) :
    tupleMap f (inLeft I J) x ⊓ tupleMap f (inRight I J) y = ⊥ ↔
      project (tupleBase f I) x ⊓ project (tupleBase f J) y = ⊥ := by
  obtain ⟨U,h,rfl⟩ := region_rep x
  obtain ⟨V,k,rfl⟩ := region_rep y
  rw [← (catStone R).injective.eq_iff,InfHomClass.map_inf,BotHomClass.map_bot,
    tuple_project,tuple_project,tupleMap,tupleMap,OpenArrow.up_open,OpenArrow.up_open,
    ← region_inter,← region_inter,← not_iff_not,← ne_eq,← ne_eq,region_ne,region_ne]
  constructor
  · rintro ⟨z,a,b⟩
    exact ⟨z.root,⟨FibrePoint.pick f (inLeft I J) z,a,rfl⟩,
      ⟨FibrePoint.pick f (inRight I J) z,b,rfl⟩⟩
  rintro ⟨_,⟨x,hx,rfl⟩,⟨y,hy,e⟩⟩
  obtain ⟨z,ex,ey⟩ := FibrePoint.combine f x y e.symm
  exact ⟨z,show FibrePoint.pick f (inLeft I J) z ∈ U by rwa [ex],
    show FibrePoint.pick f (inRight I J) z ∈ V by rwa [ey]⟩

def FibreRow.concat (p : FibreRow R T I) (q : FibreRow R T J) : FibreRow R T (I ⊕ J) :=
  ⟨p.root ⊓ q.root,Sum.elim p.slot q.slot⟩

theorem tuple_concat (p : FibreRow R T I) (q : FibreRow R T J) :
    tupleMap f (inLeft I J) (p.val f) ⊓ tupleMap f (inRight I J) (q.val f) =
      (p.concat q).val f := by
  simp only [tupleMap,FibreRow.val,OpenArrow.up_open,← region_inter]
  apply region_eq
  ext z
  change p.holds f (FibrePoint.pick f (inLeft I J) z) ∧
    q.holds f (FibrePoint.pick f (inRight I J) z) ↔ (p.concat q).holds f z
  constructor
  · rintro ⟨⟨a,k⟩,⟨b,l⟩⟩
    refine ⟨?_,?_⟩
    · exact (show z.root (p.root ⊓ q.root) by rw [InfHomClass.map_inf]; exact ⟨a,b⟩)
    rintro (i|j)
    · exact k i
    exact l j
  rintro ⟨a,h⟩
  change z.root (p.root ⊓ q.root) at a
  rw [InfHomClass.map_inf] at a
  exact ⟨⟨a.1,fun i => h (.inl i)⟩,a.2,fun j => h (.inr j)⟩

theorem tuple_split (p : FibreRow R T (I ⊕ J)) :
    ∃ q : FibreRow R T I, ∃ r : FibreRow R T J, p = q.concat r := by
  refine ⟨⟨p.root,p.slot ∘ Sum.inl⟩,⟨p.root,p.slot ∘ Sum.inr⟩,?_⟩
  have e : Sum.elim (p.slot ∘ Sum.inl) (p.slot ∘ Sum.inr) = p.slot := by
    funext i; cases i <;> rfl
  simp only [FibreRow.concat,inf_idem,e]

theorem tuple_dense (v : TupleBA f (I ⊕ J)) (n : v ≠ ⊥) :
    ∃ x y, tupleMap f (inLeft I J) x ⊓ tupleMap f (inRight I J) y ≠ ⊥ ∧
      tupleMap f (inLeft I J) x ⊓ tupleMap f (inRight I J) y ≤ v := by
  obtain ⟨U,h,⟨x,hx⟩,rfl⟩ := region_dense v n
  obtain ⟨p,k,l⟩ := h x hx
  obtain ⟨q,r,rfl⟩ := tuple_split p
  refine ⟨q.val f,r.val f,?_⟩
  rw [tuple_concat]
  exact ⟨(region_ne _).mpr ⟨_,k⟩,region_mono _ _ l⟩

theorem tuple_ext {M : Type u} [CompleteBooleanAlgebra M]
    (g h : CompleteLatticeHom (TupleBA f (I ⊕ J)) M)
    (l : ∀ x, g (tupleMap f (inLeft I J) x) = h (tupleMap f (inLeft I J) x))
    (r : ∀ y, g (tupleMap f (inRight I J) y) = h (tupleMap f (inRight I J) y)) : g = h := by
  apply complete_ext _ (tuple_span f)
  intro p
  obtain ⟨q,z,rfl⟩ := tuple_split p
  rw [← tuple_concat,InfHomClass.map_inf,InfHomClass.map_inf,l,r]

theorem tuple_product (c : Columns (tupleBase f J) (tupleBase f I)) :
    ∃ e : ProductBA (tupleBase f J) (tupleBase f I) ≃o TupleBA f (I ⊕ J),
      (∀ y, e (c.left y) = tupleMap f (inRight I J) y) ∧
      ∀ x, e (c.right x) = tupleMap f (inLeft I J) x := by
  let β : Dynamics (TupleBA f (I ⊕ J)) := ⟨fun _ => OrderIso.refl _,fun _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨g,gi,l,r,h⟩ := fixed_rectangle_column c (tupleMap f (inRight I J))
    (tupleMap f (inLeft I J)) β (fun _ _ => rfl) (fun _ _ => rfl) (by
      intro y x
      rw [inf_comm,tuple_zero,compatible_rectangle,inf_comm y,← project_inf_eq_bot]) (by
      intro v n _
      obtain ⟨x,y,k,t⟩ := tuple_dense f v n
      exact ⟨y,x,by rw [inf_comm]; exact k,by rw [inf_comm]; exact t⟩)
  let j : ProductBA (tupleBase f J) (tupleBase f I) ↪o TupleBA f (I ⊕ J) :=
    ⟨⟨g,gi⟩,by
      intro a b
      change g a ≤ g b ↔ a ≤ b
      rw [← inf_eq_left,← InfHomClass.map_inf,gi.eq_iff,inf_eq_left]⟩
  exact ⟨OrderIso.ofSurjective j (fun p => (h p).mpr (fun _ => rfl)),l,r⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
