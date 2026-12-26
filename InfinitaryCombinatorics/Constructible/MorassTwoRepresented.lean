import InfinitaryCombinatorics.Constructible.MorassTwoAtlas

/-! # Representability of operations on the native diagram

An embedding is represented only if it has an actual object code.
The unit, every move along a lower arrow, every restriction and every
finite composition of represented maps have such codes.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
variable {M : Structure.{v}} {D : M.Domain}
variable {E : Coordinates M} {H θ : E.Axis.{u}}

namespace Drawing
variable {C : Drawing E D H θ}
variable {a b c d i j x y z : H.ToType} {m n p q r t : M.Domain}

theorem preimages (C : Drawing E D H θ) : Preimages C.native := by
  constructor
  intro j i y ij hy
  obtain ⟨x,g,l,w⟩ := C.rows.stage.reaches (E.point_mem j) _ (E.point_lt.mpr ij) _
    (C.label_d.mpr hy)
  obtain ⟨a,hx,rfl⟩ := C.label_of_code (C.rows.stage.bounds (E.point_mem j) l w).1
  obtain ⟨f,t⟩ := C.rows.decode (i := i) (j := j) l
  exact ⟨a,ij,hx,f,(C.family _ _ _).mpr ⟨g,l,t⟩,C.rows.value l t w⟩

theorem rows_nonempty (C : Drawing E D H θ) (i : H.ToType) : (C.native.L i).Nonempty := by
  obtain ⟨_,_,h⟩ := C.rows.stage.cell (E.point_mem i)
  obtain ⟨_,l⟩ := (C.rows.stage.row (E.point_mem i) h).2.1
  obtain ⟨y,m,_⟩ := C.label_of_code ⟨_,_,h,l⟩
  exact ⟨y,m⟩

namespace Reads

theorem unit_iff {f : Embedding C.native a a} (F : C.Reads m f) :
    Unit_d D (E.point a) m ↔ f = Embedding.refl C.native a := by
  constructor
  · intro e
    have fixed (i) (l : i ≤ a) : f.level i = i :=
      (E.point_inj (F.level_eq l (e.1 _ (E.le_d.mpr l)))).symm
    refine Embedding.ext (fun _ h => fixed _ h) ?_ ?_
    · intro p l
      exact Point.ext ((f.point_level _ l).trans (fixed _ l))
        (E.point_inj (F.point_eq l (e.2.1 _ _ (E.le_d.mpr l) (C.label_d.mpr p.mem)))).symm
    intro t l
    exact C.code_inj ((f.source _ l).trans (fixed _ (t.lt.le.trans l)))
      ((f.target _ l).trans (fixed _ l))
      (F.image_eq l (e.2.2 _ _ _ (E.le_d.mpr l) (C.leg_code t))).symm
  rintro rfl
  refine ⟨?_,?_,?_⟩
  · intro u l
    obtain ⟨i,h,rfl⟩ := E.at_most l
    exact F.level _ h
  · intro u x l p
    obtain ⟨i,h,rfl⟩ := E.at_most l
    obtain ⟨v,m,rfl⟩ := C.label_of_code p
    exact F.point ⟨i,v,m⟩ h
  intro u v x l p
  obtain ⟨j,h,rfl⟩ := E.at_most l
  obtain ⟨i,_,rfl⟩ := E.below p.1
  obtain ⟨t,rfl,rfl,rfl⟩ := C.decode_leg p
  exact F.arrow t h

theorem across_iff {f : Embedding C.native a b} (F : C.Reads m f) :
    Across_d D (E.point a) (E.point b) m ↔ f.Across := by
  constructor
  · rintro ⟨_,⟨e,u⟩|⟨_,l⟩⟩
    · obtain rfl := E.point_inj (show E.point a = E.point b from e)
      rw [F.unit_iff.mp u]
      exact .refl _
    obtain ⟨t,s,d,rfl⟩ := C.decode_leg l.1
    rw [(F.left_iff s d).mp l]
    exact .step _ _ _
  intro h
  refine ⟨F.embedding,?_⟩
  cases h with
  | refl => exact .inl ⟨rfl,F.unit_iff.mpr rfl⟩
  | step e s d => exact .inr ⟨C.code e,(F.left_iff s d).mpr rfl⟩

theorem transport {f : Embedding C.native a b} (F : C.Reads m f)
    (g : Embedding_d D (E.point a) (E.point b) n) (e : Equal_d D (E.point a) m n) :
    C.Reads n f := by
  obtain ⟨w,W⟩ := C.read_embedding g
  exact ((F.equal_iff W).mp e).symm ▸ W

end Reads

theorem read_across (C : Drawing E D H θ) (h : Across_d D (E.point a) (E.point b) m) :
    ∃ f : Embedding C.native a b, C.Reads m f ∧ f.Across := by
  obtain ⟨f,F⟩ := C.read_embedding h.1
  exact ⟨f,F,F.across_iff.mp h⟩

/-- Every horizontal move can be made using an internal graph. -/
theorem code_across (C : Drawing E D H θ) {f : Embedding C.native a b} (h : f.Across) :
    ∃ m, C.Reads m f := by
  obtain ⟨_,_,bound⟩ := space E.zf D (E.val H)
  cases h with
  | refl a =>
    obtain ⟨m,_,g,u⟩ := bound.unit C.rows.stage (E.point_mem a)
    obtain ⟨_,F⟩ := C.read_embedding g
    exact ⟨m,F.unit_iff.mp u ▸ F⟩
  | step e s d =>
    have l := C.leg_code e
    rw [s,d] at l
    obtain ⟨m,_,g,q⟩ := bound.left C.rows.stage (E.point_mem _) l
    obtain ⟨_,F⟩ := C.read_embedding g
    exact ⟨m,(F.left_iff s d).mp q ▸ F⟩

theorem Reads.product {f : Embedding C.native a b} {g : Embedding C.native b c}
    (F : C.Reads m f) (G : C.Reads n g) :
    ∃ r, C.Reads r (f ≫ₘ g) ∧ Vertical_d D (E.point a) m n r := by
  obtain ⟨_,_,bound⟩ := space E.zf D (E.val H)
  obtain ⟨r,_,u,v⟩ := bound.multiply C.rows.stage (E.point_mem a) (E.point_mem c)
    F.embedding G.embedding
  exact ⟨r,F.compose G u.fn v,v⟩

end Drawing
end InfinitaryCombinatorics.Constructible
