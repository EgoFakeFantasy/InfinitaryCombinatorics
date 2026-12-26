import MorassTwoContinuous
import InfinitaryCombinatorics.Principles.MorassTwo.Direct
import InfinitaryCombinatorics.Constructible.MorassTwoTowers

/-! # Reading direct limits on the same drawing

Internal graphs are exactly the restrictions of the normalized
native functions to the source. This identifies prolongations even
when their two target levels differ.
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
variable {J : E.Axis.{u}} {U κ N L j a m t : M.Domain}

namespace Drawing
variable {C : Drawing E D H θ}

/-- No equality of the codomain rows is needed. -/
theorem code_eq_iff_fn_eq {e d : Arrow C.native} (s : e.src = d.src) :
    C.code e = C.code d ↔ e.fn = d.fn := by
  constructor
  · intro h
    funext x
    by_cases hx : x ∈ C.native.L e.src
    · have t := C.rep_code e x hx
      rw [h] at t
      exact E.point_inj (C.single d t (C.rep_code d x (s ▸ hx)))
    exact (e.outside x hx).trans (d.outside x (s ▸ hx)).symm
  intro h
  have st := C.rows.stage
  have v := C.leg_code d
  rw [← s] at v
  obtain ⟨_,_,ci⟩ := st.cell (E.point_mem e.src)
  obtain ⟨_,_,cj⟩ := st.cell (E.point_mem e.dst)
  obtain ⟨_,_,ck⟩ := st.cell (E.point_mem d.dst)
  apply graph_eq E.zf (st.arrow (E.point_mem _) ci cj (C.leg_code e)).fn
    (st.arrow (E.point_mem _) ci ck v).fn
  intro u x y ux uy
  have l := (st.bounds (E.point_mem _) (C.leg_code e) ux).1
  obtain ⟨z,hz,rfl⟩ := C.label_of_code l
  have t := C.rep_code e z hz
  have w := C.rep_code d z (s ▸ hz)
  rw [← h] at w
  exact (C.single e ux t).trans (C.single d w uy)

theorem Reads.prolong_iff {a b c : H.ToType} {n : M.Domain}
    {f : Embedding C.native a b} {g : Embedding C.native a c}
    (r : C.Reads m f) (q : C.Reads n g) :
    Prolong_d D (E.point a) m n ↔ g.Prolongs f := by
  constructor
  · intro h
    have level (i) (l : i < a) : f.level i = g.level i :=
      E.point_inj (q.level_eq l.le (h.1 _ (E.point_lt.mpr l) _ (r.level _ l.le)))
    refine ⟨level,?_,?_⟩
    · intro p l
      exact E.point_inj (q.point_eq l (h.2.1 _ _ _ (E.le_d.mpr l)
        (C.label_d.mpr p.mem) (r.point _ l)))
    intro e l
    have s := (f.source _ l).trans ((level _ (e.lt.trans_le l)).trans (g.source _ l).symm)
    exact (code_eq_iff_fn_eq s).mp
      (q.image_eq l (h.2.2 _ _ _ _ (E.le_d.mpr l) (C.leg_code e) (r.arrow e l)))
  intro h
  refine ⟨?_,?_,?_⟩
  · intro x l y z
    obtain ⟨i,ia,rfl⟩ := E.below l
    rw [r.level_eq ia.le z,h.level _ ia]
    exact q.level i ia.le
  · intro x y v l p z
    obtain ⟨i,ia,rfl⟩ := E.at_most l
    obtain ⟨w,hw,rfl⟩ := C.label_of_code p
    let t : Point C.native := ⟨i,w,hw⟩
    rw [r.point_eq (p := t) ia z,h.point _ ia]
    exact q.point t ia
  intro u v x y l e z
  obtain ⟨j,ja,rfl⟩ := E.at_most l
  obtain ⟨i,_,rfl⟩ := E.below e.1
  obtain ⟨d,rfl,rfl,rfl⟩ := C.decode_leg e
  have s := (f.source _ ja).trans ((h.level _ (d.lt.trans_le ja)).trans (g.source _ ja).symm)
  rw [r.image_eq ja z,(code_eq_iff_fn_eq s).mpr (h.arrow _ ja)]
  exact q.arrow d ja

namespace ReadsFamily
variable {S : Stages C.native J.ToType}
variable (r : C.ReadsFamily U S.θ S.F)
include r

theorem spans_iff : Spans_d D U (E.val J) ↔ S.Spans := by
  constructor
  · intro h
    have pair {i j : J.ToType} (ij : i < j) :
        Lefts_d D U (E.point i) (E.point j) (E.point (S.θ i)) (E.point (S.θ j)) := by
      obtain ⟨_,ci⟩ := r.cell i
      obtain ⟨_,cj⟩ := r.cell j
      exact h _ (E.point_mem j) _ (E.point_lt.mpr ij) _ _ _ _ ci cj
    refine ⟨fun _ _ ij => E.point_lt.mp (pair ij).1,?_⟩
    intro i j ij e s t
    have leg := C.leg_code e
    rw [s,t] at leg
    obtain ⟨_,l,m⟩ := (pair ij).2 _ leg
    obtain ⟨_,p,q⟩ := r.get l
    exact (q.left_iff s t).mp m ▸ p
  intro h j jh i ij a A b B ci cj
  obtain ⟨y,rfl⟩ := E.points jh
  obtain ⟨x,xy,rfl⟩ := E.below ij
  obtain rfl := r.width ci
  obtain rfl := r.width cj
  refine ⟨E.point_lt.mpr (h.1 xy),?_⟩
  intro g l
  obtain ⟨e,s,t,rfl⟩ := C.decode_leg l
  obtain ⟨m,p,q⟩ := r.put xy (h.2 xy e s t)
  exact ⟨m,p,(q.left_iff s t).mpr rfl⟩

theorem cofinal_rows_iff :
    CofinalRows_d U (E.val J) (E.val H) ↔ ∀ x, ∃ i, x < S.θ i := by
  constructor
  · intro h x
    obtain ⟨j,jh,_,_,c,l⟩ := h.2 _ (E.point_mem x)
    obtain ⟨i,rfl⟩ := E.points jh
    exact ⟨i,E.point_lt.mp (r.width c ▸ l)⟩
  intro h
  constructor
  · intro j jh a A c
    obtain ⟨i,rfl⟩ := E.points jh
    exact (r.width c).symm ▸ E.point_mem (S.θ i)
  intro x xh
  obtain ⟨y,rfl⟩ := E.points xh
  obtain ⟨i,hi⟩ := h y
  obtain ⟨B,c⟩ := r.cell i
  exact ⟨_,E.point_mem i,_,B,c,E.point_lt.mpr hi⟩

theorem direct_iff {V F : M.Domain} {k : J.ToType}
    (add : Append_d V (E.point k) U (E.point (S.θ k)) F) :
    Ends_d D V (E.point k) U ↔ S.DirectAt k := by
  constructor
  · intro h
    constructor
    · intro i ik g hg
      obtain ⟨_,l,q⟩ := r.put ik hg
      obtain ⟨j,jk,_,_,_,c,e,p⟩ := h.1 _ _ l
      obtain ⟨y,yk,rfl⟩ := E.below jk
      obtain rfl := r.width ((add.1 _ (E.point_lt.mpr ik) _ _).mpr c)
      obtain ⟨f,hf,w⟩ := r.get ((UpperAppend.before add jk).mpr e)
      exact ⟨y,E.point_lt.mp e.1,yk,f,hf,(w.prolong_iff q).mp p⟩
    intro i j ij jk f hf
    obtain ⟨_,l,q⟩ := r.put ij hf
    obtain ⟨_,c⟩ := r.cell i
    have m := E.point_lt.mpr jk
    obtain ⟨_,u,p⟩ := h.2 _ m _ _ _ _
      ((add.1 _ (E.point_lt.mpr (ij.trans jk)) _ _).mp c) ((UpperAppend.before add m).mp l)
    obtain ⟨g,hg,w⟩ := r.get u
    exact ⟨g,hg,(q.prolong_iff w).mp p⟩
  intro h
  constructor
  · intro i m l
    obtain ⟨x,xk,rfl⟩ := E.below l.1
    obtain ⟨g,hg,q⟩ := r.get l
    obtain ⟨j,xj,jk,f,hf,p⟩ := h.1 xk g hg
    obtain ⟨n,e,w⟩ := r.put xj hf
    obtain ⟨B,c⟩ := r.cell x
    have yk := E.point_lt.mpr jk
    exact ⟨_,yk,_,B,n,(add.1 _ l.1 _ _).mp c,
      (UpperAppend.before add yk).mp e,(w.prolong_iff q).mpr p⟩
  intro j jk i a A m c e
  obtain ⟨y,yk,rfl⟩ := E.below jk
  obtain ⟨x,xy,rfl⟩ := E.below e.1
  obtain rfl := r.width ((add.1 _ (E.point_lt.mpr (xy.trans yk)) _ _).mpr c)
  obtain ⟨f,hf,w⟩ := r.get ((UpperAppend.before add jk).mpr e)
  obtain ⟨g,hg,p⟩ := h.2 xy yk f hf
  obtain ⟨n,l,q⟩ := r.put (xy.trans yk) hg
  exact ⟨n,l,(w.prolong_iff q).mpr p⟩

end ReadsFamily

end Drawing
end InfinitaryCombinatorics.Constructible
