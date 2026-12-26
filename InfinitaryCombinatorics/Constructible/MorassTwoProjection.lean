import MorassTwoLevelProjection
import InfinitaryCombinatorics.Constructible.MorassTwoLongTowers
import InfinitaryCombinatorics.Principles.MorassTwo.Projected

/-! # Both directions of the projection on a single drawing

The table and the original family use precisely the same represented
ordinals. Outside the source we compare maps only up to restriction.
No well-foundedness of the external orders is used.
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
variable {J : E.Axis.{u}} {U : M.Domain}

namespace ReadsFamily
variable {S : Stages C.native J.ToType} {V : M.Domain}
variable (r : C.ReadsFamily U S.θ S.F)
include r

theorem rooted_iff : Rooted_d U (E.val J) ↔ S.Rooted := by
  constructor
  · intro h i first
    obtain ⟨_,c⟩ := r.cell i
    obtain ⟨z,empty,s⟩ := h _ (E.point_mem i) _ _ c (by
      intro y m
      obtain ⟨j,l,_⟩ := E.below m
      exact first _ l)
    obtain ⟨x,l,rfl⟩ := E.below s.predecessor_mem
    refine ⟨x,Set.ext fun y => ⟨?_,?_⟩⟩
    · intro hy
      rcases pred_cases E.zf s (E.point_lt.mpr (show y < S.θ i from hy)) with e|m
      · exact E.point_inj e
      exact (empty _ m).elim
    rintro (rfl : y = x)
    exact l
  intro h j m b B c empty
  obtain ⟨i,rfl⟩ := E.points m
  obtain rfl := r.width c
  obtain ⟨x,q⟩ := h i (fun _ l => empty _ (E.point_lt.mpr l))
  have l : x < S.θ i := (show x ∈ Iio (S.θ i) from q.symm ▸ mem_singleton x)
  have single (y) (p : y < S.θ i) : y = x :=
    show y ∈ ({x} : Set H.ToType) from q ▸ (show y ∈ Iio (S.θ i) from p)
  refine ⟨E.point x,?_,E.last.mpr ⟨l,fun y p => (single y p).le⟩⟩
  intro z zx
  obtain ⟨y,yx,_⟩ := E.below zx
  exact yx.ne (single y (yx.trans l))

omit r in
theorem projection_rows (W : RowDomain E V J H) (i : J.ToType) (a' : H.ToType) :
    (∃ B, Cell_d V (E.point i) (E.point a') B) ↔
      W.labels i = Iio a' := by
  constructor
  · rintro ⟨B,c⟩
    exact Set.ext fun x => ⟨fun l => E.point_lt.mp (W.stage.point (E.point_mem i) c l),
      fun l => ⟨_,B,c,E.point_lt.mpr l⟩⟩
  intro q
  obtain ⟨a,A,c⟩ := W.stage.cell (E.point_mem i)
  have eq : a = E.point a' := by
    apply E.zf.1.eq_of_same_members
    intro z
    constructor
    · intro za
      have h : Label_d V (E.point i) z := ⟨a,A,c,za⟩
      obtain ⟨x,rfl⟩ := E.points (W.bound i _ h)
      exact E.point_lt.mpr (show x ∈ Iio a' from q ▸ (show x ∈ W.labels i from h))
    intro m
    obtain ⟨x,l,rfl⟩ := E.below m
    have h : x ∈ W.labels i := q.symm ▸ (show x ∈ Iio a' from l)
    exact W.stage.point (E.point_mem i) c h
  exact ⟨A,eq ▸ c⟩

theorem projected (v : Projects_d U V (E.val J)) (W : RowDomain E V J H) :
    S.IsProjection W.diagram := by
  have rows (i) : W.labels i = Iio (S.θ i) := by
    obtain ⟨_,c⟩ := r.cell i
    exact (projection_rows W i (S.θ i)).mp (v.2.1 _ (E.point_mem i) _ _ c)
  refine ⟨rows,?_⟩
  intro i j g
  obtain ⟨_,ci⟩ := r.cell i
  obtain ⟨_,cj⟩ := r.cell j
  constructor
  · rintro ⟨_,p,e⟩
    obtain ⟨_,q,l⟩ := (v.2.2 _ (E.point_mem j) _ p.1 _ _ _ _ ci cj _).mp p
    obtain ⟨f,hf,d⟩ := r.get q
    refine ⟨E.point_lt.mp p.1,f,hf,?_⟩
    intro x hx
    have a : x < S.θ i := hx
    exact E.point_inj (d.level_eq a.le (l.level (e x ((rows i).symm ▸ hx))))
  rintro ⟨ij,f,hf,s⟩
  obtain ⟨m,q,d⟩ := r.put ij hf
  have em := (r.transition r.write j).map ci q
  obtain ⟨e,l⟩ := em.level_map E.zf ((E.ordinal H).mem (E.point_mem _))
    ((E.ordinal H).mem (E.point_mem _))
  refine ⟨e,(v.2.2 _ (E.point_mem j) _ q.1 _ _ _ _ ci cj _).mpr ⟨m,q,l⟩,?_⟩
  intro x hx
  have a : x < S.θ i := (show x ∈ Iio (S.θ i) from rows i ▸ hx)
  rw [s a]
  exact l.entry em (E.point_lt.mpr a) (d.level x a.le)

theorem write_projection (W : RowDomain E V J H) (p : S.IsProjection W.diagram) :
    Projects_d U V (E.val J) := by
  have row (i) := (projection_rows W i (S.θ i)).mpr (p.rows i)
  refine ⟨W.stage.diag.1,?_,?_⟩
  · intro j m b B c
    obtain ⟨i,rfl⟩ := E.points m
    exact (r.width c).symm ▸ row i
  intro y jy x xy a A b B ci cj g
  obtain ⟨j,rfl⟩ := E.points jy
  obtain ⟨i,ij,rfl⟩ := E.below xy
  obtain rfl := r.width ci
  obtain rfl := r.width cj
  obtain ⟨_,vi⟩ := row i
  obtain ⟨_,vj⟩ := row j
  constructor
  · intro l
    obtain ⟨h,e⟩ := W.decode (i := i) (j := j) l
    obtain ⟨_,f,hf,s⟩ := (p.maps i j h).mp ⟨g,l,e⟩
    obtain ⟨m,q,d⟩ := r.put ij hf
    have ar := W.stage.arrow jy vi vj l
    refine ⟨m,q,ar,?_⟩
    intro z t u
    obtain ⟨x,a,rfl⟩ := E.below (ar.fn.bound_l u).1
    have m' := e x ⟨_,_,vi,E.point_lt.mpr a⟩
    rw [s a] at m'
    exact (ar.eq m' u) ▸ d.level x a.le
  rintro ⟨m,q,l⟩
  obtain ⟨f,hf,d⟩ := r.get q
  obtain ⟨t,e,h⟩ := (p.maps i j f.level).mpr ⟨ij,f,hf,Set.eqOn_refl _ _⟩
  have eq : t = g := by
    apply graph_eq E.zf (W.stage.arrow jy vi vj e).fn l.arrow.fn
    intro z x y zx zy
    obtain ⟨w,a,rfl⟩ := E.below (l.arrow.fn.bound_l zy).1
    have h' := h w ⟨_,_,vi,E.point_lt.mpr a⟩
    exact (W.stage.value jy e zx h').trans (d.level_eq a.le (l.level zy)).symm
  exact eq ▸ e

theorem projection_iff :
    (Projects_d U V (E.val J) ∧ Diagram_d V (E.val J)) ↔
      ∃ W : RowDomain E V J H, S.IsProjection W.diagram := by
  constructor
  · rintro ⟨p,d⟩
    have st : Stage E.zf V (E.val J) := ⟨E.ordinal _,d⟩
    have w : RowDomain E V J H := by
      refine ⟨st,?_⟩
      intro i x l
      obtain ⟨_,c⟩ := r.cell i
      obtain ⟨_,v⟩ := p.2.1 _ (E.point_mem i) _ _ c
      exact (E.ordinal H).transitive _ (E.point_mem _) _ (st.point (E.point_mem i) v l)
    exact ⟨w,r.projected p w⟩
  rintro ⟨w,p⟩
  exact ⟨r.write_projection w p,w.stage.diag⟩

end ReadsFamily
end Drawing
end InfinitaryCombinatorics.Constructible
