import InfinitaryCombinatorics.Constructible.MorassTwoRows

/-! # Exact coding of lower arrows and labels

We use only the representation of membership in rows and the graphs
of the lower maps. `RowDomain.picture` and `Chart.picture` supply these
facts in arbitrary models and in a true ordinal chart respectively.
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

structure Drawing (E : Coordinates M) (D : M.Domain) (H θ : E.Axis.{u}) where
  rows : RowDomain E D H θ
  native : MorassDiagram H.ToType θ.ToType
  label_d : ∀ {i : H.ToType} {x : θ.ToType}, Label_d D (E.point i) (E.point x) ↔ x ∈ native.L i
  family : ∀ i j f, f ∈ native.F i j ↔ f ∈ rows.family i j

def RowDomain.picture (R : RowDomain E D H θ) : Drawing E D H θ :=
  ⟨R,R.diagram,Iff.rfl,fun _ _ _ => Iff.rfl⟩

namespace Drawing
variable (C : Drawing E D H θ)
variable {i j k : H.ToType} {x y : θ.ToType} {g t : M.Domain}

theorem label_of_code (a : Label_d D (E.point i) g) :
    ∃ x ∈ C.native.L i, g = E.point x := by
  obtain ⟨x,rfl⟩ := E.points (C.rows.bound _ _ a)
  exact ⟨x,C.label_d.mp a,rfl⟩

theorem arrow_rep (e : Arrow C.native) :
    ∃ g, Leg_d D (E.point e.src) (E.point e.dst) g ∧ C.rows.values e.src g e.fn := by
  obtain ⟨f,a,t⟩ := e.rep
  obtain ⟨g,m,p⟩ := (C.family _ _ _).mp a
  exact ⟨g,m,fun z hz => by rw [t (C.label_d.mp hz)]; exact p z hz⟩

def code (e : Arrow C.native) : M.Domain := Classical.choose (C.arrow_rep e)

theorem leg_code (e : Arrow C.native) :
    Leg_d D (E.point e.src) (E.point e.dst) (C.code e) :=
  (Classical.choose_spec (C.arrow_rep e)).1

theorem rep_code (e : Arrow C.native) (x : θ.ToType) (l : x ∈ C.native.L e.src) :
    Rd_entry_d (E.point x) (E.point (e.fn x)) (C.code e) :=
  (Classical.choose_spec (C.arrow_rep e)).2 _ (C.label_d.mpr l)

theorem single (e : Arrow C.native) {u v w : M.Domain}
    (m : Rd_entry_d u v (C.code e)) (n : Rd_entry_d u w (C.code e)) : v = w :=
  C.rows.stage.value (E.point_mem _) (C.leg_code e) m n

theorem code_value (e : Arrow C.native) (m : Rd_entry_d (E.point x) (E.point y) (C.code e)) :
    e.fn x = y :=
  C.rows.value (C.leg_code e) (Classical.choose_spec (C.arrow_rep e)).2 m

theorem decode_leg (m : Leg_d D (E.point i) (E.point j) g) :
    ∃ e : Arrow C.native, e.src = i ∧ e.dst = j ∧ g = C.code e := by
  obtain ⟨f,p⟩ := C.rows.decode m
  have hf := (C.family i j f).mpr ⟨g,m,p⟩
  let e := Arrow.ofMap (E.point_lt.mp m.1) hf
  refine ⟨e,rfl,rfl,?_⟩
  obtain ⟨_,_,ci⟩ := C.rows.stage.cell (E.point_mem i)
  obtain ⟨_,_,cj⟩ := C.rows.stage.cell (E.point_mem j)
  have r := C.rows.stage.arrow (E.point_mem j) ci cj m
  have s := C.rows.stage.arrow (E.point_mem j) ci cj (C.leg_code e)
  apply r.ext E.zf s
  intro v a b u w
  have l := (C.rows.stage.bounds (E.point_mem j) m u).1
  obtain ⟨x,hx,rfl⟩ := C.label_of_code l
  have t := C.rep_code e x hx
  have eq : e.fn x = f x := Arrow.ofMap_apply _ _ hx
  rw [eq] at t
  exact (r.eq u (p _ l)).trans (s.eq t w)

theorem code_inj {e d : Arrow C.native} (s : e.src = d.src) (t : e.dst = d.dst)
    (eq : C.code e = C.code d) : e = d := by
  refine Arrow.ext s t ?_
  intro x hx
  have u := C.rep_code e x hx
  rw [eq] at u
  exact E.point_inj (C.single d u (C.rep_code d _ (s ▸ hx)))

theorem code_pair (e : Arrow C.native) {u v : M.Domain}
    (m : Rd_entry_d u v (C.code e)) :
    ∃ x ∈ C.native.L e.src, u = E.point x ∧ v = E.point (e.fn x) := by
  obtain ⟨x,hx,rfl⟩ := C.label_of_code
    (C.rows.stage.bounds (E.point_mem e.dst) (C.leg_code e) m).1
  exact ⟨x,hx,rfl,C.single e m (C.rep_code e x hx)⟩

theorem code_product {e d t : Arrow C.native} (l : e.dst = d.src)
    (s : t.src = e.src) (r : t.dst = d.dst) :
    Product_d (C.code e) (C.code d) (C.code t) ↔ t = e.thenMap d l := by
  constructor
  · intro p
    refine Arrow.ext s r ?_
    intro x hx
    have u : x ∈ C.native.L e.src := s ▸ hx
    have v : e.fn x ∈ C.native.L d.src := l ▸ e.maps u
    have w := p _ _ _ (C.rep_code e x u) (C.rep_code d _ v)
    exact (C.code_value t w).trans (e.thenMap_apply d l u).symm
  rintro rfl x y z m n
  obtain ⟨w,hw,rfl,rfl⟩ := C.code_pair e m
  have v : e.fn w ∈ C.native.L d.src := l ▸ e.maps hw
  have p := C.rep_code (e.thenMap d l) w hw
  rw [Arrow.thenMap_apply _ _ _ hw] at p
  rw [C.single d n (C.rep_code d _ v)]
  exact p

theorem critical_code (p : Point C.native) (l : p.level < i) :
    Critical_d D (E.point p.level) (E.point p.val) ↔ p.IsSplit := by
  have m := E.point_mem p.level
  constructor
  · rintro ⟨_,_,_,_,_,s,c,h,t,f,u,out⟩
    obtain ⟨j,rfl⟩ := E.successor_index s l
    obtain ⟨v,z⟩ := C.rows.decode t
    obtain rfl := C.rows.stage.value (E.point_mem j) t u (z _ (C.label_d.mpr p.mem))
    refine ⟨j,E.last.mp s,v,(C.family _ _ _).mpr ⟨_,t,z⟩,?_,?_⟩
    · exact fun _ hx => C.rows.value t z (f _ (E.point_lt.mpr hx))
    exact fun a => out (C.rows.stage.point m c (C.label_d.mpr a))
  rintro ⟨j,e,f,h,w,out⟩
  obtain ⟨g,q,t⟩ := (C.family _ _ _).mp h
  obtain ⟨_,_,c,a⟩ := C.label_d.mpr p.mem
  refine ⟨_,_,_,g,_,E.last.mpr e,c,a,q,?_,t _ (C.label_d.mpr p.mem),?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := E.below hx
    have b := (C.rows.stage.row m c).1.transitive _ a _ hx
    have u := t v ⟨_,_,c,b⟩
    rw [show f v = v from w hv] at u
    exact u
  exact fun b => out (C.label_d.mp ⟨_,_,c,b⟩)

end Drawing

namespace Chart
variable {O : Ordinals.{u,v} M} {α β : Ordinal.{u}}
variable (C : Chart O D α β) (h : C.Laws)

theorem label_d {i : α.ToType} {x : β.ToType} :
    Label_d D (O.point i) (O.point x) ↔ x ∈ C.L i := by
  constructor
  · rintro ⟨w,A,a,m⟩
    obtain ⟨rfl,rfl⟩ := C.table.eq (O.point_mem i) a (C.cell i)
    exact m
  exact fun m => ⟨_,_,C.cell i,m⟩

theorem leg_d {i j : α.ToType} {g : M.Domain} :
    Leg_d D (O.point i) (O.point j) g ↔ C.Member i j g := by
  constructor
  · rintro ⟨l,w,A,a,m⟩
    obtain ⟨rfl,rfl⟩ := C.table.eq (O.point_mem j) a (C.cell j)
    exact ⟨O.point_lt.mp l,m⟩
  exact fun m => ⟨O.point_lt.mpr m.1,_,_,C.cell j,m.2⟩

def picture : Drawing O.coordinates D (O.axis α) (O.axis β) where
  rows := ⟨⟨O.ordinal α,C.write h⟩,by
    rintro i x ⟨_,_,e,m⟩
    obtain ⟨rfl,rfl⟩ := C.table.eq (O.point_mem i) e (C.cell i)
    exact C.sub _ _ m⟩
  native := C.native h
  label_d := C.label_d
  family := by
    intro i j f
    constructor
    · rintro ⟨g,l,v⟩
      exact ⟨g,C.leg_d.mpr l,fun _ m => v _ (C.label_d.mp m)⟩
    rintro ⟨g,l,v⟩
    exact ⟨g,C.leg_d.mp l,fun _ m => v _ (C.label_d.mpr m)⟩

abbrev code (e : Arrow (C.native h)) : M.Domain := (C.picture h).code e

theorem member_code (e : Arrow (C.native h)) : C.Member e.src e.dst (C.code h e) :=
  C.leg_d.mp ((C.picture h).leg_code e)

theorem code_inj {e d : Arrow (C.native h)} (s : e.src = d.src) (t : e.dst = d.dst)
    (eq : C.code h e = C.code h d) : e = d := (C.picture h).code_inj s t eq

end Chart
end InfinitaryCombinatorics.Constructible
