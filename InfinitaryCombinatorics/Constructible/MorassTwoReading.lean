import InfinitaryCombinatorics.Constructible.MorassTwoArrows
import InfinitaryCombinatorics.Principles.MorassTwo.Embeddings
import MorassTwoEmbeddings

/-! # Reading all three functions of an embedding

`Reads` asserts only functionhood and the actual entries. Order,
splitting, commutation and composition are not translation fields.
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

/-- A pointwise, single-code presentation of a native embedding. -/
structure Reads (m : M.Domain) (f : Embedding (C.native) a b) : Prop where
  functions : Functions_d D (E.point a) (E.point b) m
  level : ∀ i ≤ a, Level_d m (E.point i) (E.point (f.level i))
  point : ∀ p : Point (C.native), p.level ≤ a →
    Point_d m (E.point p.level) (E.point p.val) (E.point (f.point p).val)
  arrow : ∀ e : Arrow (C.native), e.dst ≤ a →
    Image_d m (E.point e.src) (E.point e.dst) (C.code e) (C.code (f.arrow e))

namespace Reads
variable {C} {f g : Embedding (C.native) a b}
variable (R : C.Reads m f)
include R

theorem level_eq (l : i ≤ a) (t : Level_d m (E.point i) y) : y = E.point (f.level i) := by
  obtain ⟨_,_,_,e⟩ := R.functions.level (E.le_d.mpr l)
  exact (e _ t).trans (e _ (R.level _ l)).symm

theorem point_eq {p : Point (C.native)} (l : p.level ≤ a)
    (t : Point_d m (E.point p.level) (E.point p.val) y) : y = E.point (f.point p).val := by
  obtain ⟨_,_,_,e⟩ := R.functions.point (E.le_d.mpr l) (R.level _ l) (C.label_d.mpr p.mem)
  exact (e _ t).trans (e _ (R.point p l)).symm

theorem image_eq {e : Arrow (C.native)} (l : e.dst ≤ a)
    (t : Image_d m (E.point e.src) (E.point e.dst) (C.code e) z) :
    z = C.code (f.arrow e) := by
  obtain ⟨_,_,_,w⟩ := R.functions.image (E.le_d.mpr l) (R.level _ (e.lt.le.trans l))
    (R.level _ l) (C.leg_code e)
  exact (w _ t).trans (w _ (R.arrow e l)).symm

theorem equal_iff (Q : C.Reads n g) :
    Equal_d D (E.point a) m n ↔ f = g := by
  constructor
  · intro eq
    have level (i) (l : i ≤ a) : f.level i = g.level i :=
      E.point_inj (Q.level_eq l (eq.1 _ _ (E.le_d.mpr l) (R.level _ l)))
    refine Embedding.ext (fun i l => level i l) ?_ ?_
    · intro p l
      refine Point.ext ((f.point_level _ l).trans ((level _ l).trans (g.point_level _ l).symm)) ?_
      exact E.point_inj (Q.point_eq l (eq.2.1 _ _ _ (E.le_d.mpr l)
        (C.label_d.mpr p.mem) (R.point _ l)))
    intro e l
    refine C.code_inj ((f.source _ l).trans ((level _ (e.lt.le.trans l)).trans
      (g.source _ l).symm)) ((f.target _ l).trans ((level _ l).trans (g.target _ l).symm)) ?_
    exact Q.image_eq l (eq.2.2 _ _ _ _ (E.le_d.mpr l) (C.leg_code e) (R.arrow _ l))
  rintro rfl
  refine ⟨?_,?_,?_⟩
  · intro u v l d
    obtain ⟨i,ia,rfl⟩ := E.at_most l
    rw [R.level_eq ia d]
    exact Q.level i ia
  · intro u x y l p t
    obtain ⟨i,ia,rfl⟩ := E.at_most l
    obtain ⟨v,hv,rfl⟩ := C.label_of_code p
    let q : Point (C.native) := ⟨i,v,hv⟩
    rw [R.point_eq (p := q) ia t]
    exact Q.point q ia
  intro u v x y l e t
  obtain ⟨j,ja,rfl⟩ := E.at_most l
  obtain ⟨i,_,rfl⟩ := E.below e.1
  obtain ⟨d,rfl,rfl,rfl⟩ := C.decode_leg e
  rw [R.image_eq ja t]
  exact Q.arrow d ja

theorem unique (Q : C.Reads m g) : f = g :=
  (R.equal_iff Q).mp ⟨fun _ _ _ t => t,fun _ _ _ _ _ t => t,fun _ _ _ _ _ _ t => t⟩

end Reads

/-- Read the first coordinate, normalized by the identity beyond the
endpoint. -/
theorem read_levels (r : Functions_d D (E.point a) (E.point b) m) :
    ∃ L : H.ToType → H.ToType, (∀ i ≤ a, L i ≤ b ∧ Level_d m (E.point i) (E.point (L i))) ∧
      ∀ i, ¬ i ≤ a → L i = i := by
  have get (i : H.ToType) : ∃ j : H.ToType,
      (i ≤ a → j ≤ b ∧ Level_d m (E.point i) (E.point j)) ∧ (¬ i ≤ a → j = i) := by
    by_cases l : i ≤ a
    · obtain ⟨y,v,t,_⟩ := r.level (E.le_d.mpr l)
      obtain ⟨j,u,rfl⟩ := E.at_most v
      exact ⟨j,fun _ => ⟨u,t⟩,fun z => (z l).elim⟩
    exact ⟨i,fun z => (l z).elim,fun _ => rfl⟩
  choose L s t using get
  exact ⟨L,s,t⟩

variable {L : H.ToType → H.ToType}
variable (func : Functions_d D (E.point a) (E.point b) m)
variable (s : ∀ i ≤ a, L i ≤ b ∧ Level_d m (E.point i) (E.point (L i)))
include func s

theorem read_points :
    ∃ P : Point (C.native) → Point (C.native),
      (∀ p : Point (C.native), p.level ≤ a → (P p).level = L p.level ∧
        Point_d m (E.point p.level) (E.point p.val) (E.point (P p).val)) ∧
      ∀ p : Point (C.native), ¬ p.level ≤ a → P p = p := by
  have get (p : Point (C.native)) : ∃ q : Point (C.native),
      (p.level ≤ a → q.level = L p.level ∧
        Point_d m (E.point p.level) (E.point p.val) (E.point q.val)) ∧
      (¬ p.level ≤ a → q = p) := by
    by_cases l : p.level ≤ a
    · obtain ⟨_,v,t,_⟩ := func.point (E.le_d.mpr l) (s _ l).2 (C.label_d.mpr p.mem)
      obtain ⟨x,hx,rfl⟩ := C.label_of_code v
      exact ⟨⟨_,x,hx⟩,fun _ => ⟨rfl,t⟩,fun z => (z l).elim⟩
    exact ⟨p,fun z => (l z).elim,fun _ => rfl⟩
  choose P e t using get
  exact ⟨P,e,t⟩

theorem read_arrows :
    ∃ T : Arrow (C.native) → Arrow (C.native),
      (∀ e : Arrow (C.native), e.dst ≤ a → (T e).src = L e.src ∧ (T e).dst = L e.dst ∧
        Image_d m (E.point e.src) (E.point e.dst) (C.code e) (C.code (T e))) ∧
      ∀ e : Arrow (C.native), ¬ e.dst ≤ a → T e = e := by
  have get (e : Arrow (C.native)) : ∃ t : Arrow (C.native),
      (e.dst ≤ a → t.src = L e.src ∧ t.dst = L e.dst ∧
        Image_d m (E.point e.src) (E.point e.dst) (C.code e) (C.code t)) ∧
      (¬ e.dst ≤ a → t = e) := by
    by_cases l : e.dst ≤ a
    · obtain ⟨_,v,t,_⟩ := func.image (E.le_d.mpr l) (s _ (e.lt.le.trans l)).2
        (s _ l).2 (C.leg_code e)
      obtain ⟨z,u,w,rfl⟩ := C.decode_leg v
      exact ⟨z,fun _ => ⟨u,w,t⟩,fun y => (y l).elim⟩
    exact ⟨e,fun z => (l z).elim,fun _ => rfl⟩
  choose T e t using get
  exact ⟨T,e,t⟩

end Drawing
end InfinitaryCombinatorics.Constructible
