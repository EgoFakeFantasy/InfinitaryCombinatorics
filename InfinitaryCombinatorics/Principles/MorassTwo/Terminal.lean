import InfinitaryCombinatorics.Principles.MorassTwo.Refinement
import InfinitaryCombinatorics.Principles.MorassTwo.Separation

/-! # Common final lower arrows and completion at a repeated coordinate

The mixed factorization of the underlying gap-one diagram gives a
single common final *embedding*, with a cut above any specified bound.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set Cardinal
universe u

variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y} {a b c d x y z : X}

namespace Arrow

theorem from_product {p : Arrow M} (s : p.src = x) (d : p.dst = z)
    (l : x < y) (m : y < z) {f g h}
    (_u : f ∈ M.F x z) (rep : EqOn p.fn f (M.L x))
    (v : g ∈ M.F x y) (w : h ∈ M.F y z) (r : EqOn f (h ∘ g) (M.L x)) :
    p = (ofMap l v).thenMap (ofMap m w) rfl := by
  refine Arrow.ext s d ?_
  intro a b
  have t : a ∈ M.L x := s ▸ b
  erw [thenMap_apply _ _ _ t,ofMap_apply l v t,ofMap_apply m w (M.maps v t)]
  exact (rep t).trans (r t)

theorem left_congr {u v : Arrow M} {s : u.src = x} {d : u.dst = y}
    {s' : v.src = x} {d' : v.dst = y} (h : u = v) :
    Embedding.left u s d = Embedding.left v s' d' := by
  subst v
  rfl

theorem common {p q : Arrow M} (s : p.src = x) (d : p.dst = z)
    (v : q.src = y) (w : q.dst = z) (lim : ¬ ∃ j, LastBefore j z) :
    ∃ a, x < a ∧ y < a ∧ a < z ∧
      ∃ r : Embedding M a z, r.Across ∧
        ∃ u : Embedding M x a, ∃ t : Embedding M y a,
          u.Across ∧ t.Across ∧ Embedding.left p s d = u ≫ₘ r ∧ Embedding.left q v w = t ≫ₘ r := by
  subst x y z
  obtain ⟨f,hf,ef⟩ := p.rep
  obtain ⟨g,hg,eg⟩ := q.rep
  rw [w] at hg
  have m := q.lt.trans_eq w
  obtain ⟨a,l,n,b,h,hh,i,hi,j,hj,r,t⟩ := M.mixed p.lt m lim hf hg
  refine ⟨a,l,n,b,_,.step (ofMap b hh) rfl rfl,_,_,.step (ofMap l hi) rfl rfl,
    .step (ofMap n hj) rfl rfl,?_,?_⟩
  · erw [Embedding.left_left]
    exact left_congr (x := p.src) (y := p.dst) (v := (ofMap l hi).thenMap (ofMap b hh) rfl)
      (from_product rfl rfl l b hf ef hi hh r)
  erw [Embedding.left_left]
  exact left_congr (x := q.src) (y := p.dst) (v := (ofMap n hj).thenMap (ofMap b hh) rfl)
    (from_product rfl w n b hg eg hj hh t)

end Arrow

namespace Embedding.Across

theorem common {p : Embedding M x z} {q : Embedding M y z}
    (hp : Across p) (hq : Across q) (l : x < z) (m : y < z)
    (lim : ¬ ∃ j, LastBefore j z) (az : a < z) :
    ∃ b, x < b ∧ y < b ∧ a < b ∧ b < z ∧ ∃ r : Embedding M b z, Across r ∧
      ∃ u : Embedding M x b, ∃ v : Embedding M y b,
        Across u ∧ Across v ∧ p = u ≫ₘ r ∧ q = v ≫ₘ r := by
  obtain ⟨t,s,d,rfl⟩ := hp.strict l
  obtain ⟨w,g,e,rfl⟩ := hq.strict m
  obtain ⟨i,xi,yi,iz,c,hc,u,v,hu,hv,r,t'⟩ := Arrow.common s d g e lim
  have k := max_lt az iz
  have later : ∃ b, max a i < b ∧ b < z := by
    by_contra! h
    exact lim ⟨_,k,fun y yz => le_of_not_gt fun j => yz.not_ge (h y j)⟩
  obtain ⟨b,j,bz⟩ := later
  have ib := (le_max_right a i).trans_lt j
  obtain ⟨f,h,hf,hh,rfl⟩ := hc.factor ib.le bz.le
  refine ⟨b,xi.trans ib,yi.trans ib,(le_max_left _ _).trans_lt j,bz,h,hh,_,_,
    hu.comp hf,hv.comp hf,?_,?_⟩
  · rw [assoc,r]
  rw [assoc,t']

end Embedding.Across

/-! ## Repetition among the proper levels -/

open Order Ordinal

/-- Every target point has an ancestor at every specified earlier row. -/
class Preimages (M : MorassDiagram X Y) : Prop where
  get : ∀ {j i y}, i < j → y ∈ M.L j → ∃ x, M.Edge i x j y

instance [WellFoundedLT X] : Preimages M := ⟨fun l h => M.ancestor l h⟩

variable [OrderTop X] {S : Stages M A}

namespace Atlas

def Repeats (R : Atlas S) (y : X) : Prop :=
  ∀ {i x}, (R.P i x y).Nonempty → ∃ z, y < z ∧ (R.P i x z).Nonempty

/-- The limit and boundedness requirements used in terminal assembly. -/
structure Room (R : Atlas S) : Prop where
  limit : ¬ ∃ j, LastBefore j (⊤ : X)
  bound : ∃ a : X, a < ⊤ ∧ ∀ y, a < y → R.Repeats y

variable (R : Atlas S)

theorem room_of_cof (limit : 1 < Order.cof (Iio (⊤ : X)))
    (size : #(Σ i, Iio (S.θ i)) < Order.cof (Iio (⊤ : X))) : R.Room := by
  classical
  constructor
  · rintro ⟨i,h⟩
    let u : Iio (⊤ : X) := ⟨i,h.1⟩
    exact limit.not_ge ((Order.cof_le (s := {u}) (fun a =>
      ⟨u,rfl,h.2 _ a.property⟩)).trans_eq (mk_singleton _))
  let B : Set (Iio (⊤ : X)) := {u | ¬ R.Repeats u.val}
  have token (u : B) : ∃ p : Σ i, Iio (S.θ i),
      (R.P p.1 p.2.val u.val.val).Nonempty ∧
        ∀ z, (R.P p.1 p.2.val z).Nonempty → z ≤ u.val.val := by
    have n : ¬ R.Repeats u.val.val := u.property
    unfold Repeats at n
    obtain ⟨i,m⟩ := not_forall.mp n
    obtain ⟨x,k⟩ := not_forall.mp m
    obtain ⟨⟨p,hp⟩,k⟩ := not_imp.mp k
    exact ⟨⟨i,⟨x,R.low hp⟩⟩,⟨p,hp⟩,fun z hz => le_of_not_gt fun l => k ⟨z,l,hz⟩⟩
  choose f m b using token
  have inj : Function.Injective f := by
    intro u v e
    apply Subtype.ext
    apply Subtype.ext
    exact le_antisymm (b v _ (e ▸ m u)) (b u _ (e.symm ▸ m v))
  have small := (mk_le_of_injective inj).trans_lt size
  have n : ¬ IsCofinal B := fun h => small.not_ge (Order.cof_le h)
  unfold IsCofinal at n
  obtain ⟨a,h⟩ := not_forall.mp n
  refine ⟨_,a.property,?_⟩
  intro y l i x m
  obtain ⟨p,hp⟩ := m
  have q : R.Repeats y := by
    by_contra bad
    exact h ⟨⟨y,R.proper hp⟩,bad,l.le⟩
  exact q ⟨p,hp⟩

theorem room [WellFoundedLT X] {κ : Cardinal.{u}} (inf : ℵ₀ ≤ κ)
    (lower : Ordinal.type (fun a b : Iio (⊤ : X) => a < b) = (Order.succ κ).ord)
    (upper : #A ≤ κ) (narrow : ∀ i, #(Iio (S.θ i)) < κ) : R.Room := by
  have eq : Order.cof (Iio (⊤ : X)) = Order.succ κ := by
    rw [← cof_type,lower,(isRegular_succ inf).cof_ord]
  apply R.room_of_cof
  · rw [eq]
    exact (one_lt_aleph0.trans_le inf).trans (Order.lt_succ _)
  rw [eq,mk_sigma]
  apply lt_of_le_of_lt _ (Order.lt_succ _)
  exact (sum_le_mk_mul_iSup _).trans
    ((mul_le_mul' upper (ciSup_le' fun i => (narrow i).le)).trans_eq (mul_eq_self inf))

end Atlas

open Embedding

namespace Atlas
variable (R : Atlas S) {i j k : A} {p : Embedding M x y}

/-! ## Closing a repeated coordinate -/

/-- A proper upper stage, a piece, and a final lower arrow. -/
def terminal (i : A) : Set (Embedding M (S.θ i) ⊤) :=
  {f | ∃ j, i < j ∧ ∃ x y, ∃ p ∈ R.P j x y, ∃ b : Embedding M (S.θ i) x,
    S.Bounded i j b ∧ ∃ t : Embedding M y ⊤, Across t ∧ f = b ≫ₘ p ≫ₘ t}

theorem compose {u v} (ij : i < j) (hu : u ∈ S.F i j) (hv : v ∈ R.terminal j) :
    u ≫ₘ v ∈ R.terminal i := by
  obtain ⟨k,jk,x,y,p,hp,b,hb,t,ht,rfl⟩ := hv
  exact ⟨k,ij.trans jk,x,y,p,hp,_,hb.pre ij jk hu,t,ht,(assoc _ _ _).symm⟩

theorem together {q : Embedding M z d} (hp : p ∈ R.P i x y) (hq : q ∈ R.P j z d)
    (t : Arrow M) (h : t.dst < ⊤) (o : A) :
    ∃ k, i < k ∧ j < k ∧ o < k ∧ ∃ a b, ∃ r ∈ R.P k a b,
      (∃ f ∈ S.F i k, Fits p r f (R.low hp).le) ∧
      (∃ g ∈ S.F j k, Fits q r g (R.low hq).le) ∧ r.Covers (.arrow t) := by
  obtain ⟨l,il,jl,_,a,b,u,hu,⟨f,hf,m⟩,g,hg,n⟩ := R.joint hp hq o
  obtain ⟨k,lk,ok,c,d,r,hr,v,hv,lift,cov⟩ := R.capture hu t h o
  exact ⟨k,il.trans lk,jl.trans lk,ok,c,d,r,hr,
    ⟨_,S.compose il lk hf hv,m.trans lift⟩,⟨_,S.compose jl lk hg hv,n.trans lift⟩,cov⟩

theorem close [S.Separation] (hp : p ∈ R.P i x y) (rep : R.Repeats y)
    {t : Embedding M y ⊤} (ht : Across t) :
    ∃ f ∈ R.terminal i, ∃ s : Embedding M x (S.θ i), Across s ∧ p ≫ₘ t = s ≫ₘ f := by
  obtain ⟨z,l,q,hq⟩ := rep (i := i) (x := x) ⟨p,hp⟩
  obtain ⟨u,v,hu,hv,rfl⟩ := ht.factor l.le le_top
  obtain ⟨a,src,dst,rfl⟩ := hu.strict l
  obtain ⟨j,ij,_,_,b,c,r,hr,⟨f,hf,m⟩,⟨g,hg,n⟩,cov⟩ :=
    R.together hp hq a (dst.trans_lt (R.proper hq)) i
  have lt : f.level x < g.level x := by
    apply lt_of_not_ge
    intro h
    exact l.not_ge (n.eq.symm.trans_le ((r.strict.monotoneOn n.le m.le h).trans_eq m.eq))
  obtain ⟨d,hd,e⟩ := slide_of_image m.le n.le m.eq n.eq a src dst cov
  obtain ⟨w,B,hB,s,hs,k,hk,lift⟩ := Stages.Separation.at_stage (S := S) j ij hf hg (R.low hp) rfl rfl lt hd
  have wb := hk.le.trans n.le
  obtain ⟨k',hk',tr⟩ := hk.carry r wb n.le rfl n.eq
  refine ⟨_,⟨j,ij,_,_,_,R.cut hr wb rfl,B,hB,_,hk'.comp hv,rfl⟩,s,hs,?_⟩
  rw [m.comm,assoc,← assoc (r.cut _ _),e,assoc,← assoc (f.cut _ _),lift,assoc,assoc,← assoc k,tr,
    assoc]

end Atlas
namespace Atlas
variable (R : Atlas S) {i j k : A} {p : Embedding M x y}

variable [S.Lifting] [S.Separation]

/-! ## Directedness and intermediate factors -/

omit [S.Separation] in
theorem enlarge (ij : i < j) (hp : p ∈ R.P j x y)
    {b : Embedding M (S.θ i) x} (hb : S.Bounded i j b)
    {t : Embedding M y z} (ht : Across t) (yz : y < z) (zt : z < ⊤) (o : A) :
    ∃ k, i < k ∧ o < k ∧ ∃ a, ∃ r ∈ R.P k a z,
      ∃ d : Embedding M (S.θ i) a, S.Bounded i k d ∧ b ≫ₘ p ≫ₘ t = d ≫ₘ r := by
  obtain ⟨k,jk,ok,a,r,hr,f,hf,s,hs,e⟩ := R.move hp yz zt ht o
  refine ⟨k,ij.trans jk,ok,a,r,hr,_,(hb.map ij jk hf rfl).post hs (R.low hr),?_⟩
  rw [e,assoc,assoc]

theorem directed (room : R.Room) {u v} (hu : u ∈ R.terminal i) (hv : v ∈ R.terminal j)
    (o : A) :
    ∃ n, i < n ∧ j < n ∧ o < n ∧ ∃ w ∈ R.terminal n,
      ∃ f ∈ S.F i n, ∃ g ∈ S.F j n, u = f ≫ₘ w ∧ v = g ≫ₘ w := by
  obtain ⟨k,ik,x,y,p,hp,b,hb,r,hr,rfl⟩ := hu
  obtain ⟨l,jl,x',y',q,hq,c,hc,t,ht,rfl⟩ := hv
  obtain ⟨a,atop,rep⟩ := room.bound
  obtain ⟨z,yz,y'z,az,zt,d,hd,s,s',hs,hs',rfl,rfl⟩ :=
    hr.common ht (R.proper hp) (R.proper hq) room.limit atop
  obtain ⟨m,im,_,u,P,hP,B,hB,e⟩ := R.enlarge ik hp hb hs yz zt o
  obtain ⟨n,jn,_,v,Q,hQ,C,hC,e'⟩ := R.enlarge jl hq hc hs' y'z zt o
  obtain ⟨w,mw,nw,ow,y₀,T,hT,⟨f,hf,F,u'⟩,g,hg,G,v'⟩ := R.align hP hQ o
  obtain ⟨W,hW,L,hL,mv⟩ := R.close hT (rep z az) hd
  refine ⟨w,im.trans mw,jn.trans nw,ow,W,hW,_,
    (hB.map im mw hf F).finish hL,_,(hC.map jn nw hg G).finish hL,?_,?_⟩
  · calc
      _ = (b ≫ₘ p ≫ₘ s) ≫ₘ d := by rw [assoc,assoc]
      _ = (B ≫ₘ P) ≫ₘ d := congrArg (fun a => a ≫ₘ d) e
      _ = (B ≫ₘ f.cut hB.lt.le F ≫ₘ T) ≫ₘ d := congrArg (fun a => (B ≫ₘ a) ≫ₘ d) u'
      _ = _ := by simp only [assoc,mv]
  calc
    _ = (c ≫ₘ q ≫ₘ s') ≫ₘ d := by rw [assoc,assoc]
    _ = (C ≫ₘ Q) ≫ₘ d := congrArg (fun a => a ≫ₘ d) e'
    _ = (C ≫ₘ g.cut hC.lt.le G ≫ₘ T) ≫ₘ d := congrArg (fun a => (C ≫ₘ a) ≫ₘ d) v'
    _ = _ := by simp only [assoc,mv]

theorem factor (room : R.Room) {u} (hu : u ∈ R.terminal i) (ij : i < j) :
    ∃ p ∈ S.F i j, ∃ v ∈ R.terminal j, u = p ≫ₘ v := by
  obtain ⟨k,_,_,jk,w,hw,f,hf,_,_,rfl,_⟩ := R.directed room hu hu j
  obtain ⟨p,hp,q,hq,rfl⟩ := S.factor ij jk hf
  exact ⟨p,hp,_,R.compose jk hq hw,assoc _ _ _⟩

theorem finish (room : R.Room) (hp : p ∈ R.P i x y) {t : Embedding M y ⊤} (ht : Across t) :
    ∃ f ∈ R.terminal i, ∃ s : Embedding M x (S.θ i), Across s ∧ p ≫ₘ t = s ≫ₘ f := by
  obtain ⟨a,l,h⟩ := room.bound
  obtain ⟨z,yz,_,az,zt,r,hr,s,_,hs,_,rfl,_⟩ :=
    ht.common ht (R.proper hp) (R.proper hp) room.limit l
  obtain ⟨j,ij,_,b,u,hu,f,hf,v,hv,e⟩ := R.move hp yz zt hs i
  obtain ⟨g,hg,q,hq,m⟩ := R.close hu (h z az) hr
  obtain ⟨t,ht,w,hw,b'⟩ := S.lift_at ij hf (R.low hp) rfl (hv.comp hq)
  refine ⟨_,R.compose ij hw hg,t,ht,?_⟩
  calc
    _ = (p ≫ₘ s) ≫ₘ r := (assoc _ _ _).symm
    _ = (f.cut (R.low hp).le rfl ≫ₘ v ≫ₘ u) ≫ₘ r := congrArg (fun a => a ≫ₘ r) e
    _ = _ := by rw [assoc,assoc,m,← assoc v,← assoc,b',assoc]

end Atlas
namespace Atlas
variable (R : Atlas S) {i : A} {p : Embedding M x y}

variable [S.Lifting] [S.Separation] [Preimages M]

/-! ## The three unions -/

omit [OrderTop X] in
theorem enter (l : x < y) (m : (M.L y).Nonempty) :
    ∃ t : Arrow M, t.src = x ∧ t.dst = y := by
  obtain ⟨z,hz⟩ := m
  obtain ⟨_,_,_,f,hf,_⟩ := Preimages.get (M := M) l hz
  exact ⟨Arrow.ofMap l hf,rfl,rfl⟩

theorem proper_piece (room : R.Room) (rows : ∀ a, (M.L a).Nonempty) (hp : p ∈ R.P i x y) :
    ∃ j, ∃ u ∈ R.terminal j, ∃ a, ∃ l : a < S.θ j, ∃ e : u.level a = y,
      ∃ b : Embedding M x a, p = b ≫ₘ u.cut l.le e := by
  have yt := R.proper hp
  have later : ∃ z, y < z ∧ z < (⊤ : X) := by
    by_contra! h
    exact room.limit ⟨y,yt,fun i it => le_of_not_gt fun j => it.not_ge (h i j)⟩
  obtain ⟨z,yz,zt⟩ := later
  obtain ⟨t,_,d⟩ := enter yz (rows z)
  obtain ⟨j,_,_,a,b,r,hr,f,hf,m,v,hv,e⟩ := R.capture hp t (d.trans_lt zt) i
  have yb : y < b := yz.trans_le (d.symm.trans_le (e.symm ▸ r.arrow_le hv))
  have low : f.level x < a := m.le.lt_of_ne (fun q => yb.ne
    (m.eq.symm.trans ((congrArg r.level q).trans r.top)))
  obtain ⟨w,s,k⟩ := enter (R.proper hr) (rows ⊤)
  obtain ⟨u,hu,h,hh,eq⟩ := R.finish room hr (Across.step w s k)
  obtain ⟨g,s',d',rfl⟩ := hh.strict (R.low hr)
  have wa := left_fixed w s k
  have ga := left_fixed g s' d'
  have eqL (i : X) (hi : i < a) : r.level i = u.level i := by
    have q := congrArg (fun p => p.level i) eq
    rw [then_level _ _ hi.le,wa.level _ (r.lt hi),then_level _ _ hi.le,ga.level _ hi] at q
    exact q
  have uy := (eqL _ low).symm.trans m.eq
  have fa := low.trans (R.low hr)
  refine ⟨j,u,hu,_,fa,uy,f.cut (R.low hp).le rfl,?_⟩
  have er : r.cut m.le m.eq = u.cut fa.le uy := by
    apply Embedding.ext
    · intro z l
      rw [cut_level _ _ _ l,cut_level _ _ _ l,eqL _ (lt_of_le_of_lt l low)]
    · intro z l
      have h' := l.trans_lt low
      have q := congrArg (fun p => p.point z) eq
      rw [then_point _ _ h'.le,wa.point _ ((r.point_level _ h'.le).trans_lt (r.lt h')),
        then_point _ _ h'.le,ga.point _ h'] at q
      rw [cut_point _ _ _ l,cut_point _ _ _ l,q]
    intro z l
    have h' := l.trans_lt low
    have q := congrArg (fun p => p.arrow z) eq
    rw [then_arrow _ _ h'.le,wa.arrow _ ((r.target _ h'.le).trans_lt (r.lt h')),
      then_arrow _ _ h'.le,ga.arrow _ h'] at q
    rw [cut_arrow _ _ _ l,cut_arrow _ _ _ l,q]
  exact m.comm.trans (congrArg (fun g => f.cut (R.low hp).le rfl ≫ₘ g) er)

theorem cover_level (room : R.Room) (rows : ∀ a, (M.L a).Nonempty) (l : y < ⊤) :
    ∃ j, ∃ u ∈ R.terminal j, ∃ a < S.θ j, u.level a = y := by
  obtain ⟨i,x,p,hp⟩ := R.level _ l
  obtain ⟨j,u,hu,a,h,e,_⟩ := R.proper_piece room rows hp
  exact ⟨j,u,hu,a,h,e⟩

theorem cover_point (room : R.Room) (rows : ∀ a, (M.L a).Nonempty) (v : Point M) :
    ∃ j, ∃ u ∈ R.terminal j, u.Covers (.point v) := by
  rcases (le_top : v.level ≤ ⊤).eq_or_lt with e|l
  · obtain ⟨a,h,_⟩ := room.bound
    obtain ⟨x,_,hx,f,hf,eq⟩ := Preimages.get (M := M) h (show v.val ∈ M.L ⊤ from e ▸ v.mem)
    let t := Arrow.ofMap h hf
    obtain ⟨i,b,p,hp,z,d,pz⟩ := R.point ⟨a,x,hx⟩ h
    obtain ⟨u,hu,s,_,law⟩ := R.finish room hp (Across.step t rfl rfl)
    refine ⟨i,u,hu,s.point z,s.point_le d.le,?_⟩
    have q := congrArg (fun p => p.point z) law
    erw [then_point p (left t rfl rfl) d.le,pz,
      left_point (p := ⟨a,x,hx⟩) t (show t.src = a from rfl) (show t.dst = ⊤ from rfl) rfl,
      then_point s u d.le] at q
    exact q.symm.trans (Point.ext e.symm ((Arrow.ofMap_apply h hf hx).trans eq))
  obtain ⟨i,b,p,hp,z,d,pz⟩ := R.point v l
  obtain ⟨j,u,hu,a,h,e,B,be⟩ := R.proper_piece room rows hp
  refine ⟨j,u,hu,B.point z,(B.point_le d.le).trans h.le,?_⟩
  rw [be,then_point _ _ d.le,cut_point _ _ _ (B.point_le d.le)] at pz
  exact pz

theorem cover_arrow (room : R.Room) (rows : ∀ a, (M.L a).Nonempty) (v : Arrow M) :
    ∃ j, ∃ u ∈ R.terminal j, u.Covers (.arrow v) := by
  rcases (le_top : v.dst ≤ ⊤).eq_or_lt with e|l
  · obtain ⟨a,h,_⟩ := room.bound
    have mid : ∃ z, v.src < z ∧ z < ⊤ := by
      by_contra! m
      exact room.limit ⟨v.src,v.lt.trans_eq e,fun i it =>
        le_of_not_gt fun j => it.not_ge (m i j)⟩
    obtain ⟨y,sy,yt⟩ := mid
    obtain ⟨r,t,_,d,s',d',m,w⟩ := v.factor sy (yt.trans_eq e.symm)
    obtain ⟨i,b,p,hp,z,c,pz⟩ := R.arrow r (d.trans_lt yt)
    obtain ⟨u,hu,s,_,law⟩ := R.finish room hp (Across.step t m.symm (d'.trans e))
    refine ⟨i,u,hu,s.arrow z,s.arrow_le c.le,?_⟩
    have q := congrArg (fun p => p.arrow z) law
    rw [then_arrow _ _ c.le,pz,left_arrow _ _ _ rfl,then_arrow _ _ c.le] at q
    exact q.symm.trans w.symm
  obtain ⟨i,b,p,hp,z,d,pz⟩ := R.arrow v l
  obtain ⟨j,u,hu,a,h,e,B,be⟩ := R.proper_piece room rows hp
  refine ⟨j,u,hu,B.arrow z,(B.arrow_le d.le).trans h.le,?_⟩
  rw [be,then_arrow _ _ d.le,cut_arrow _ _ _ (B.arrow_le d.le)] at pz
  exact pz

end Atlas
end InfinitaryCombinatorics.MorassTwo
