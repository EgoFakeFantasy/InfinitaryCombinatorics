import InfinitaryCombinatorics.Constructible.MorassTwoRepresented
import MorassTwoPull

/-! # Recovering a bounded factor

If g and g ∘ f have actual graph codes, the graph of f is obtained by
separation inside the model. The crucial cancellation on arrows follows
from naturality and point injectivity. No assumption that arbitrary
external maps are sets of the model enters this argument.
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

variable {f : Embedding C.native a b} {g : Embedding C.native b c}

/-- Exact readings, with the uniqueness clause expressed directly. -/
theorem reads_of_exact
    (lv : ∀ i ≤ a, ∀ y, Level_d m (E.point i) y ↔ y = E.point (f.level i))
    (pt : ∀ p : Point C.native, p.level ≤ a → ∀ y,
      Point_d m (E.point p.level) (E.point p.val) y ↔ y = E.point (f.point p).val)
    (im : ∀ e : Arrow C.native, e.dst ≤ a → ∀ t,
      Image_d m (E.point e.src) (E.point e.dst) (C.code e) t ↔ t = C.code (f.arrow e)) :
    C.Reads m f := by
  refine ⟨⟨?_,?_,?_⟩,fun i l => (lv i l _).mpr rfl,fun p l => (pt p l _).mpr rfl,
    fun e l => (im e l _).mpr rfl⟩
  · intro u l
    obtain ⟨i,h,rfl⟩ := E.at_most l
    exact ⟨_,E.le_d.mpr (f.le h),(lv i h _).mpr rfl,fun _ => (lv i h _).mp⟩
  · intro u v x l w z
    obtain ⟨i,h,rfl⟩ := E.at_most l
    obtain rfl := (lv i h _).mp w
    obtain ⟨y,hy,rfl⟩ := C.label_of_code z
    let p : Point C.native := ⟨i,y,hy⟩
    have t := C.label_d.mpr (f.point p).mem
    rw [f.point_level p h] at t
    exact ⟨_,t,(pt p h _).mpr rfl,fun _ => (pt p h _).mp⟩
  intro u v s z x l w r b
  obtain ⟨j,h,rfl⟩ := E.at_most l
  obtain ⟨i,_,rfl⟩ := E.below b.1
  obtain ⟨e,rfl,rfl,rfl⟩ := C.decode_leg b
  obtain rfl := (lv _ (e.lt.le.trans h) _).mp w
  obtain rfl := (lv _ h _).mp r
  have t := C.leg_code (f.arrow e)
  rw [f.source _ h,f.target _ h] at t
  exact ⟨_,t,(im e h _).mpr rfl,fun _ => (im e h _).mp⟩

namespace Reads
variable (G : C.Reads n g) (F : C.Reads p (f ≫ₘ g))
include G F

theorem pull_level (l : i ≤ a) :
    PullLevel_d (E.point b) n p (E.point i) t ↔ t = E.point (f.level i) := by
  constructor
  · rintro ⟨m,_,w,s⟩
    obtain ⟨j,h,rfl⟩ := E.at_most m
    have eq := (G.level_eq h w).symm.trans (F.level_eq l s)
    rw [Embedding.then_level _ _ l] at eq
    exact congrArg E.point (g.strict.injOn h (f.le l) (E.point_inj eq))
  rintro rfl
  have v := F.level i l
  rw [Embedding.then_level _ _ l] at v
  exact ⟨E.le_d.mpr (f.le l),_,G.level _ (f.le l),v⟩

theorem pull_point (w : Point C.native) (l : w.level ≤ a) :
    PullPoint_d D (E.point b) n p (E.point w.level) (E.point w.val) t ↔
      t = E.point (f.point w).val := by
  have h := f.point_le l
  constructor
  · rintro ⟨_,_,q,lab,u,v⟩
    obtain rfl := (G.pull_level F l).mp q
    rw [← f.point_level _ l] at lab u
    obtain ⟨x,hx,rfl⟩ := C.label_of_code lab
    let y : Point C.native := ⟨(f.point w).level,x,hx⟩
    have eq := (G.point_eq (p := y) h u).symm.trans (F.point_eq (p := w) l v)
    rw [Embedding.then_point _ _ l] at eq
    have e : y = f.point w := g.point_inj h h (Point.ext
      ((g.point_level y h).trans (g.point_level (f.point w) h).symm) (E.point_inj eq))
    exact congrArg (fun z => E.point z.val) e
  rintro rfl
  have v := F.point w l
  rw [Embedding.then_point _ _ l] at v
  exact ⟨_,_,(G.pull_level F l).mpr (congrArg E.point (f.point_level _ l)),
    C.label_d.mpr (f.point w).mem,G.point _ h,v⟩

theorem pull_image (e : Arrow C.native) (l : e.dst ≤ a) :
    PullImage_d D (E.point b) n p (E.point e.src) (E.point e.dst) (C.code e) t ↔
      t = C.code (f.arrow e) := by
  have h := f.arrow_le l
  have sl := e.lt.le.trans l
  constructor
  · rintro ⟨_,_,_,s,d,leg,u,v⟩
    obtain rfl := (G.pull_level F sl).mp s
    obtain rfl := (G.pull_level F l).mp d
    obtain ⟨r,rs,rd,rfl⟩ := C.decode_leg leg
    have s' := rs.trans (f.source e l).symm
    have d' := rd.trans (f.target e l).symm
    have m := d'.trans_le h
    rw [← rs,← rd] at u
    have eq := (G.image_eq m u).symm.trans (F.image_eq l v)
    rw [Embedding.then_arrow _ _ l] at eq
    have t : r = f.arrow e := g.arrow_inj m h (C.code_inj
      ((g.source _ m).trans ((congrArg g.level s').trans (g.source _ h).symm))
      ((g.target _ m).trans ((congrArg g.level d').trans (g.target _ h).symm)) eq)
    exact congrArg C.code t
  rintro rfl
  have v := F.arrow e l
  rw [Embedding.then_arrow _ _ l] at v
  exact ⟨_,_,_,(G.pull_level F sl).mpr (congrArg E.point (f.source _ l)),
    (G.pull_level F l).mpr (congrArg E.point (f.target _ l)),C.leg_code _,G.arrow _ h,v⟩

theorem cancel : ∃ m, C.Reads m f := by
  obtain ⟨W,K,bd⟩ := space E.zf D (E.val H)
  obtain ⟨m,_,r⟩ := bd.pull_picture E.zf (E.ordinal H) (E.point b) n p
  refine ⟨m,reads_of_exact ?_ ?_ ?_⟩
  · intro i l y
    rw [r.level _ _ (E.point_mem i),G.pull_level F l]
    exact ⟨And.right,fun e => ⟨e.symm ▸ bd.level _ (E.point_mem _),e⟩⟩
  · intro w l y
    rw [r.point _ _ _ (E.point_mem w.level) (C.label_d.mpr w.mem),G.pull_point F w l]
    exact ⟨And.right,fun e => ⟨e.symm ▸ bd.label _ _ (C.label_d.mpr (f.point w).mem),e⟩⟩
  intro e l t
  rw [r.image _ _ _ _ (E.point_mem e.dst) (C.leg_code e),G.pull_image F e l]
  exact ⟨And.right,fun w => ⟨w.symm ▸ bd.arrow _ _ _ (C.leg_code (f.arrow e)),w⟩⟩

end Reads

namespace ReadsFamily
variable {J : E.Axis.{u}} {U : M.Domain} {S : Stages C.native J.ToType}
variable (B : C.ReadsFamily U S.θ S.F)
variable {u v : J.ToType} {b' : Embedding C.native (S.θ u) x}
include B

theorem code_bounded (uv : u < v) (h : S.Bounded u v b') :
    ∃ m, C.Reads m b' := by
  let _ := C.preimages
  obtain ⟨e,s,d⟩ := Atlas.enter h.lt (C.rows_nonempty _)
  have l := Embedding.Across.step e s d
  obtain ⟨_,R⟩ := C.code_across l
  obtain ⟨_,_,F⟩ := B.put uv (h.finish l)
  exact R.cancel F

theorem bounded_iff (uv : u < v) (R : C.Reads m b') :
    Bounded_d D U (E.point u) (E.point v) (E.point (S.θ u)) (E.point (S.θ v))
      (E.point x) m ↔ S.Bounded u v b' := by
  constructor
  · rintro ⟨l,_,h⟩
    refine ⟨E.point_lt.mp l,?_⟩
    intro t ht
    obtain ⟨_,T⟩ := C.code_across ht
    obtain ⟨_,q,z⟩ := h _ (T.across_iff.mpr ht)
    obtain ⟨_,w,V⟩ := B.get q
    exact (R.vertical_iff T V).mp z ▸ w
  intro h
  refine ⟨E.point_lt.mpr h.lt,R.embedding,?_⟩
  intro r e
  obtain ⟨t,T,ht⟩ := C.read_across e
  obtain ⟨n,q,N⟩ := B.put uv (h.finish ht)
  exact ⟨n,q,(R.vertical_iff T N).mpr rfl⟩

end ReadsFamily
end Drawing
end InfinitaryCombinatorics.Constructible
