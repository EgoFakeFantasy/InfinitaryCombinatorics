import MorassStraightThread

/-! # Extending a coordinate along the straight arrows of a path

No ordinal subtraction is needed. An arbitrary old coordinate gives a
cofinal prescription by applying the commuting straight arrows. The
coordinates below the starting row are determined by the guide.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate MoveAlong_d / moveAlong_m (D q i x j y) in M :=
  ⟪∃ f, Along_d(D,q,i,j,f) ∧ rd_entry0_sat_l(x,y,f)⟫

set_predicate Slide_d / slideAlong_m (D q p i x) in M :=
  ⟪rd_entry0_sat_l(i,x,p) ∧
    ∀ j y f, rd_entry0_sat_l(j,y,p) → Along_d(D,q,i,j,f) → rd_entry0_sat_l(x,y,f)⟫

theoremₛ MoveAlong_d.edge (m : MoveAlong_d D q i x j y) : Edge_d D i x j y := by
  obtain ⟨f,s,e⟩ := m
  exact ⟨_,s.map,e⟩

theoremₛ MoveAlong_d.lift (m : MoveAlong_d D q i x j y)
    (ctx : Stage Z D h) (hq : Path_d D h q) (a : Along_d D q j k f)
    (b : MoveAlong_d D q i x k z) : Rd_entry_d y z f := by
  obtain ⟨_,p,e⟩ := m
  obtain ⟨_,t,d⟩ := b
  obtain ⟨_,r,c⟩ := p.comp a ctx hq
  obtain rfl := r.unique t ctx hq
  obtain ⟨ad,_,_,_,kc,_⟩ := a
  obtain ⟨l,n⟩ := ctx.get (hq.idx kc) ad (ctx.bounds (ctx.down (hq.idx kc) ad.1) p.map e).2
  exact ctx.value (hq.idx kc) r.map (c _ _ _ e n) d ▸ n

theoremₛ Path_d.slide (hq : Path_d D h q) (ctx : Limit Z D h)
    (st : Straighten_d D h) (ih : M.mem i h) (pt : Pt_d D i x) :
    ∃ p, Path_d D h p ∧ Slide_d D q p i x := by
  let I := pairs Z
  obtain ⟨W,bound⟩ := path_bound Z D
  obtainₛ S, add := ⟪h ∪ W⟫
  obtainₛ A, _rel, read := ⟪j, y ∈ S | j ∈ h ∧ MoveAlong_d(D,q,i,x,j,y)⟫ using I
  have edge j y : Rd_entry_d j y A ↔ M.mem j h ∧ MoveAlong_d D q i x j y := by
    refine (read _ _).trans ⟨fun a => a.2.2,fun a => ?_⟩
    exact ⟨(add _).mpr (.inl a.1),(add _).mpr (.inr
      (bound _ _ (ctx.pts a.1 a.2.edge).2)),a⟩
  have go j (jh : M.mem j h) (ij : M.mem i j) : ∃ y, Rd_entry_d j y A := by
    obtain ⟨f,s⟩ := hq.along st ih jh ij
    obtain ⟨y,e⟩ := ctx.get jh s.map pt
    exact ⟨y,(edge _ _).mpr ⟨jh,f,s,e⟩⟩
  have guide : Guide Z D h A := by
    refine ⟨ctx.toStage,?_,?_,?_⟩
    · intro j y e
      obtain ⟨jh,a⟩ := (edge _ _).mp e
      exact ⟨jh,(ctx.pts jh a.edge).2⟩
    · intro j jh
      obtain ⟨k,kh,ik,jk⟩ := ctx.above ih jh
      exact ⟨k,jk,go _ kh ik⟩
    intro j y k z jk jy kz
    obtain ⟨jh,a⟩ := (edge _ _).mp jy
    obtain ⟨kh,b⟩ := (edge _ _).mp kz
    obtain ⟨f,s⟩ := hq.along st jh kh jk
    exact ⟨f,s.map,a.lift ctx.toStage hq s b⟩
  obtain ⟨p,hp,hit⟩ := guide.path
  obtain ⟨j,jh,ij⟩ := ctx.lim.2.2 _ ih
  obtain ⟨y,m⟩ := go j jh ij
  obtain ⟨w,iw⟩ := hp.get ih
  have wx := ctx.uniq jh (hp.edge ij iw (hit _ _ m)) ((edge _ _).mp m).2.edge
  refine ⟨p,hp,wx ▸ iw,?_⟩
  intro k z f kz s
  obtain ⟨a,e⟩ := ctx.get (hp.idx kz) s.map pt
  exact hp.eq (hit k a ((edge _ _).mpr ⟨hp.idx kz,f,s,e⟩)) kz ▸ e

theoremₛ Slide_d.later (d : Slide_d D q p i x)
    (ctx : Stage Z D h) (hq : Path_d D h q) (hp : Path_d D h p)
    (st : Straighten_d D h) (ij : M.mem i j) (jy : Rd_entry_d j y p) :
    Slide_d D q p j y := by
  refine ⟨jy,?_⟩
  intro k z g kz v
  obtain ⟨f,u⟩ := hq.along st (hp.idx d.1) (hp.idx jy) ij
  obtain ⟨r,a,_⟩ := u.comp v ctx hq
  exact MoveAlong_d.lift (show MoveAlong_d D q i x j y from ⟨f,u,d.2 _ _ _ jy u⟩)
    ctx hq v ⟨r,a,d.2 _ _ _ kz a⟩

theoremₛ Shadow_d.slide (s : Shadow_d D p q i x) (ctx : Stage Z D h)
    (hq : Path_d D h q) : Slide_d D q p i x := by
  refine ⟨s.entry,?_⟩
  rintro j y f jy ⟨m,_,_,ia,jb,e,_⟩
  exact s.lift ctx hq ia jy jb m e

end InfinitaryCombinatorics.Jensen.Morass
