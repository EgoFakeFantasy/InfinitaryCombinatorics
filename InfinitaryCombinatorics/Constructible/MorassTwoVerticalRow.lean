import InfinitaryCombinatorics.Constructible.MorassTwoStages
import InfinitaryCombinatorics.Principles.MorassTwo.VerticalRow
import MorassTwoColumnRows

/-! # Coding a native vertical limit along the same path

The path graph and the rank graph remain in the original model.
Strictness and coverage are checked on the old representative rows.
No external well-foundedness is needed for this reading.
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

variable {J W : E.Axis.{u}} {p U V T : M.Domain}
namespace Drawing
variable {C : Drawing E D H θ} {S : Stages C.native J.ToType} {τ : J.ToType → H.ToType}

structure ReadsVertical (C : Drawing E D H θ) {S : Stages C.native J.ToType}
    {τ : J.ToType → H.ToType} (U p T : M.Domain) (R : S.VerticalRow τ W.ToType) : Prop where
  relation : M.IsSetRelation (pairs E.zf) T
  source : ∀ r x, Rd_entry_d r x T → Column_d D U p r
  values : ∀ i (a : C.native.L (τ i)) x,
    AtColumn_d T (E.point i) (E.point a.val) x ↔ x = E.point (R.val i a)

namespace ReadsFamily
variable (r : C.ReadsFamily U S.θ S.F)
variable (ctx : Along E.zf D (E.val H) U V (E.val J) p)
include r ctx

theorem projection_path :
    ∃ τ : J.ToType → H.ToType, S.LevelPath τ ∧
      ∀ i, Rd_entry_d (E.point i) (E.point (τ i)) p := by
  have at_level (i : J.ToType) :
      ∃ x < S.θ i, Rd_entry_d (E.point i) (E.point x) p := by
    obtain ⟨_,t⟩ := ctx.path.get (E.point_mem i)
    obtain ⟨x,rfl⟩ := E.points (ctx.inside t)
    obtain ⟨_,_,c,m⟩ := ctx.coordinate t
    exact ⟨x,E.point_lt.mp (r.width c ▸ m),t⟩
  choose τ below values using at_level
  refine ⟨τ,⟨below,?_⟩,values⟩
  intro i j ij
  obtain ⟨_,l,h⟩ := ctx.lift (values i) (values j) (E.point_lt.mpr ij)
  obtain ⟨f,m,b⟩ := r.get l
  exact ⟨f,m,E.point_inj (b.level_eq (below i).le h).symm⟩

variable (v : ∀ i, Rd_entry_d (E.point i) (E.point (τ i)) p)
include v

theorem vertical_path : S.LevelPath τ := by
  obtain ⟨_,h,t⟩ := r.projection_path ctx
  have e := funext fun i => E.point_inj (ctx.path.eq (t i) (v i))
  exact e ▸ h

theorem read_vertical (rank : ColumnRank_d D U p T (E.val W)) :
    ∃ R : S.VerticalRow τ W.ToType, C.ReadsVertical U p T R := by
  have acts (i : J.ToType) (a : C.native.L (τ i)) :
      ∃ z : W.ToType, AtColumn_d T (E.point i) (E.point a.val) (E.point z) := by
    obtain ⟨_,m⟩ := rank.map ctx (i := E.point i) (u := E.point a.val)
      ⟨_,v i,C.label_d.mpr a.property⟩
    obtain ⟨z,rfl⟩ := E.points (rank.target m)
    exact ⟨z,m⟩
  choose value h using acts
  have path := r.vertical_path ctx v
  refine ⟨⟨path,value,?_,?_,?_⟩,rank.2.1,fun _ _ t => rank.col t,?_⟩
  · intro i a b l
    exact E.point_lt.mp ((rank.strict ctx (h i a) (h i b)).mp (E.point_lt.mpr l))
  · intro z
    obtain ⟨_,_,m⟩ := rank.covers (E.point_mem z)
    obtain ⟨_,t,l⟩ := rank.source m
    obtain ⟨i,rfl⟩ := E.points (ctx.path.idx t)
    obtain rfl := ctx.path.eq t (v i)
    obtain ⟨x,hx,rfl⟩ := C.label_of_code l
    exact ⟨i,⟨x,hx⟩,E.point_inj (rank.single E.zf (h i _) m)⟩
  · intro i j f ij hf l a b m
    obtain ⟨_,t,s⟩ := r.put ij hf
    have k := s.level _ (path.below i).le
    rw [l] at k
    have step : Rise_d D U p (E.point i) (E.point a.val) (E.point j) (E.point b.val) :=
      ⟨_,_,_,v i,v j,t,k,C.label_d.mpr a.property,m ▸ s.point ⟨τ i,a.val,a.property⟩
        (path.below i).le⟩
    exact E.point_inj (rank.single E.zf (rank.move ctx (h i a) step) (h j b))
  · intro i a x
    exact ⟨fun t => rank.single E.zf t (h i a),fun e => e.symm ▸ h i a⟩

end ReadsFamily

namespace ReadsVertical
variable (ctx : Along E.zf D (E.val H) U V (E.val J) p)
variable (v : ∀ i, Rd_entry_d (E.point i) (E.point (τ i)) p)
include ctx v

theorem decode {r i u : M.Domain} (col : Column_d D U p r) (e : Rd_entry_d i u r) :
    ∃ j, ∃ a : C.native.L (τ j), i = E.point j ∧ u = E.point a.val := by
  obtain ⟨_,t,l⟩ := col.site e
  obtain ⟨j,rfl⟩ := E.points (ctx.path.idx t)
  obtain rfl := ctx.path.eq t (v j)
  obtain ⟨x,hx,rfl⟩ := C.label_of_code l
  exact ⟨j,⟨x,hx⟩,rfl,rfl⟩

variable {R : S.VerticalRow τ W.ToType} (m : C.ReadsVertical U p T R)
include m

theorem write : ColumnRank_d D U p T (E.val W) := by
  refine ⟨E.ordinal W,m.relation,?_,?_,?_,?_⟩
  · intro r x h
    have col := m.source _ _ h
    obtain ⟨_,_,e⟩ := col.2.1
    obtain ⟨j,a,rfl,rfl⟩ := decode (C := C) ctx v col e
    have q := (m.values j a x).mp ⟨_,e,h⟩
    exact ⟨col,q.symm ▸ E.point_mem (R.val j a)⟩
  · intro r col
    obtain ⟨_,_,e⟩ := col.2.1
    obtain ⟨j,a,rfl,rfl⟩ := decode (C := C) ctx v col e
    obtain ⟨_,t,n⟩ := (m.values j a _).mpr rfl
    obtain rfl := col.ext E.zf (m.source _ _ n) e t
    exact ⟨_,n⟩
  · intro x l
    obtain ⟨z,rfl⟩ := E.points l
    obtain ⟨i,a,rfl⟩ := R.full z
    obtain ⟨_,_,n⟩ := (m.values i a _).mpr rfl
    exact ⟨_,n⟩
  intro r s x y a b
  have c := m.source _ _ a
  have d := m.source _ _ b
  obtain ⟨i,u,w,e,f⟩ := ctx.pair c d
  obtain ⟨j,h,rfl,rfl⟩ := decode (C := C) ctx v c e
  obtain ⟨k,l,t,rfl⟩ := decode (C := C) ctx v d f
  obtain rfl := E.point_inj t
  obtain rfl := (m.values j h x).mp ⟨_,e,a⟩
  obtain rfl := (m.values j l y).mp ⟨_,f,b⟩
  rw [ctx.test c d e f,E.point_lt,E.point_lt,(R.strict j).lt_iff_lt]
  rfl

end ReadsVertical

theorem ReadsFamily.vertical_iff (r : C.ReadsFamily U S.θ S.F)
    (ctx : Along E.zf D (E.val H) U V (E.val J) p)
    (v : ∀ i, Rd_entry_d (E.point i) (E.point (τ i)) p) :
    ColumnRank_d D U p T (E.val W) ↔
      ∃ R : S.VerticalRow τ W.ToType, C.ReadsVertical U p T R :=
  ⟨r.read_vertical ctx v,fun ⟨_,h⟩ => h.write ctx v⟩

end Drawing
end InfinitaryCombinatorics.Constructible
