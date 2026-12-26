import InfinitaryCombinatorics.Constructible.MorassTwoReading

/-! # From one coded map to a native embedding

Order and commutation use exactly the indicated graph entries. The
horizontal square is reflected by equality on the source of the
composite lower arrow.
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
variable (C : Drawing E D H θ)
variable {a b c i j k : H.ToType} {m n r x y z : M.Domain}

theorem read_embedding (e : Embedding_d D (E.point a) (E.point b) m) :
    ∃ f : Embedding (C.native) a b, C.Reads m f := by
  obtain ⟨L,s,off⟩ := read_levels e.fn
  obtain ⟨P,p,op⟩ := C.read_points e.fn s
  obtain ⟨T,t,ot⟩ := C.read_arrows e.fn s
  have strict : StrictMonoOn L (Iic a) := by
    intro i ia j ja l
    exact E.point_lt.mp (e.2.1.2.1 _ _ _ _ (E.point_lt.mpr l) (E.le_d.mpr ja)
      (s _ ia).2 (s _ ja).2)
  have top := E.point_inj (e.level_eq (.inl rfl) (s a le_rfl).2 e.2.1.1)
  refine ⟨⟨L,P,T,strict,top,fun q l => (p q l).1,?_,
      fun d l => (t d l).1,fun d l => (t d l).2.1,?_,?_,?_,off,op,ot⟩,
    e.fn,fun _ l => (s _ l).2,fun q l => (p q l).2,fun d l => (t d l).2.2⟩
  · intro u v l h' r
    have m := (p v (h'.symm.trans_le l)).2
    have z := C.label_d.mpr v.mem
    rw [← h'] at m z
    exact E.point_lt.mp (e.2.1.2.2.1 _ _ _ _ _ (E.le_d.mpr l)
      (C.label_d.mpr u.mem) z (E.point_lt.mpr r) (p u l).2 m)
  · intro q l v
    have r := (p q l.le).1.trans_lt ((strict l.le (show a ≤ a from le_rfl) l).trans_eq top)
    apply (C.critical_code _ r).mp
    rw [(p q l.le).1]
    exact e.2.1.2.2.2 _ _ _ _ (E.point_lt.mpr l) ((C.critical_code _ l).mpr v)
      (s _ l.le).2 (p q l.le).2
  · intro d g z l
    have u := t d (z.trans_le (g.lt.le.trans l))
    have v := t g l
    have w := t (d.thenMap g z) l
    have j := u.2.1.trans ((congrArg L z).trans v.1.symm)
    refine ⟨j,(C.code_product j (w.1.trans u.1.symm) (w.2.1.trans v.2.1.symm)).mp ?_⟩
    have gd := C.leg_code g
    have gi := v.2.2
    rw [← z] at gd gi
    have comp := (C.code_product (t := d.thenMap g z) z rfl rfl).mpr rfl
    exact e.2.2.1 _ _ _ _ _ _ _ _ _ (E.le_d.mpr l) (C.leg_code d) gd
      (C.leg_code (d.thenMap g z)) comp u.2.2 gi w.2.2
  intro d u v l r
  have m := r.1.trans_le (d.lt.le.trans l)
  have n := r.2.1.trans_le l
  refine ⟨(p u m).1.trans ((congrArg L r.1).trans (t d l).1.symm),
    (p v n).1.trans ((congrArg L r.2.1).trans (t d l).2.1.symm),?_⟩
  have x := (p u m).2
  have y := (p v n).2
  rw [r.1] at x
  rw [r.2.1] at y
  have z := C.rep_code d u.val (r.1 ▸ u.mem)
  rw [r.2.2] at z
  exact C.code_value (T d)
    (e.2.2.2 _ _ _ _ _ _ _ _ (E.le_d.mpr l) (C.leg_code d) z (t d l).2.2 x y)

end Drawing
end InfinitaryCombinatorics.Constructible
