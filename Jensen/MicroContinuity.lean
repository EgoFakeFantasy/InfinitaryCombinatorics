import MicroInitial

/-! # Unions of end extensions

To test a comparison at a limit we can use any old row containing
the larger point. To find a least element we need just one old row
meeting the given set. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G H J K O S γ δ η ξ  : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF}

theoremₛ LimitRows.sub (h : LimitRows Z ω γ U L) (d : M.mem δ γ)
    (v : Layer_d (pairs Z) ω δ V N) : M.MemberSubset V U :=
  fun x xv => (h.points x).mpr ⟨_,_,_,d,v,xv⟩

theoremₛ LimitRows.back (h : LimitRows Z ω γ U L) (p : PriorSound Z ω γ)
    (d : M.mem δ γ) (v : Layer_d (pairs Z) ω δ V N)
    (yv : M.mem y V) (e : Rd_entry_d x y L) : M.mem x V ∧ Rd_entry_d x y N := by
  obtain ⟨η,X,R,k,l,a,b,r⟩ := (h.edges _ _).mp e
  rcases p.compare d v k l with g|g
  · have xv := g.down (p k l).well a yv r
    exact ⟨xv,(g.test xv yv).mp r⟩
  exact ⟨g.1 _ a,(g.test a b).mpr r⟩

theoremₛ LimitRows.grows (h : LimitRows Z ω γ U L) (p : PriorSound Z ω γ)
    (d : M.mem δ γ) (v : Layer_d (pairs Z) ω δ V N) : Grows_d V N U L := by
  classical
  refine ⟨h.sub d v,fun x xv y yu => ?_⟩
  by_cases yv : M.mem y V
  · exact ⟨fun e => .inr (h.back p d v yv e).2,fun e =>
      (h.edges x y).mpr ⟨δ,V,N,d,v,xv,yv,e.resolve_left fun n => n yv⟩⟩
  obtain ⟨η,X,R,k,l,b⟩ := (h.points _).mp yu
  have g := (p.compare d v k l).resolve_right fun t => yv (t.1 _ b)
  exact ⟨fun _ => .inl yv,fun _ => (h.edges x y).mpr
    ⟨η,X,R,k,l,g.1 _ xv,b,(g.2 _ xv _ b).mpr (.inl yv)⟩⟩

theoremₛ LimitRows.order (h : LimitRows Z ω γ U L) (p : PriorSound Z ω γ) : Order L U := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x _ e
    obtain ⟨_,_,_,d,v,a,_,r⟩ := (h.edges _ _).mp e
    exact (p d v).well.irr _ a r
  · intro x y z _ _ zu xy yz
    obtain ⟨_,_,_,d,v,zz⟩ := (h.points _).mp zu
    obtain ⟨yy,b⟩ := h.back p d v zz yz
    obtain ⟨xx,a⟩ := h.back p d v yy xy
    exact (h.edges x z).mpr ⟨_,_,_,d,v,xx,zz,(p d v).well.trans xx yy zz a b⟩
  · intro x y xu yu
    obtain ⟨_,_,_,d,v,a⟩ := (h.points _).mp xu
    obtain ⟨_,_,_,k,l,b⟩ := (h.points _).mp yu
    rcases p.compare d v k l with g|g
    · have c := g.1 _ a
      exact ((p k l).well.cmp c b).imp_right fun e => e.imp
        ((h.grows p k l).test c b).mpr ((h.grows p k l).test b c).mpr
    have c := g.1 _ b
    exact ((p d v).well.cmp a c).imp_right fun e => e.imp
      ((h.grows p d v).test a c).mpr ((h.grows p d v).test c a).mpr
  · rintro T sub ⟨x,xt⟩
    obtain ⟨δ,V,N,d,v,a⟩ := (h.points _).mp (sub _ xt)
    obtainₛ D, r := ⟪z ∈ T | z ∈ V⟫
    obtain ⟨y,yd,m⟩ := (p d v).well.least D (fun _ t => ((r _).mp t).2)
      ⟨x,(r x).mpr ⟨xt,a⟩⟩
    obtain ⟨yt,yv⟩ := (r y).mp yd
    refine ⟨y,yt,fun z zt => ?_⟩
    have g := h.grows p d v
    classical
    by_cases zv : M.mem z V
    · exact (m z ((r z).mpr ⟨zt,zv⟩)).imp_right (g.test yv zv).mpr
    exact .inr ((g.2 y yv z (sub _ zt)).mpr (.inl zv))

theoremₛ LimitRows.later (h : LimitRows Z ω γ U L) (p : PriorSound Z ω γ)
    (d : M.mem δ γ) (v : Layer_d (pairs Z) ω δ V N) : M.mem V U := by
  obtain ⟨η,k,t⟩ := h.lim.2.2 δ d
  obtain ⟨X,R,l⟩ := layer_ex Z (h.lim.1.mem k) (sub_comp v.1 ((h.lim.1.mem k).transitive _ t))
  exact h.sub k l _ ((p k l).2.2.2 _ t V N v).1

theoremₛ LimitRows.sound (h : LimitRows Z ω γ U L) (p : PriorSound Z ω γ)
    (hw : M.IsOmega ω) : Sound_d (pairs Z) ω γ U L := by
  have wo := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨V,N,v⟩ := layer_ex Z wo (sub_id _)
  have z := p h.wg v
  have w := h.grows p h.wg v
  have sub := sub_comp z.1.2.2.1 w.1
  refine ⟨⟨h.lim.1,?_,sub,?_⟩,ordered_iff.mpr (h.order p),
    w.zero Z hw z.1.2.2.1 z.2.2.1,fun _ d _ _ l => ⟨h.later p d l,h.grows p d l⟩⟩
  · intro x xu y yx
    obtain ⟨_,_,_,d,l,a⟩ := (h.points _).mp xu
    exact h.sub d l _ ((p d l).1.2.1 _ a _ yx)
  · intro x
    constructor
    · intro xg
      refine ⟨?_,h.lim.1.mem xg⟩
      obtain ⟨η,k,t⟩ := h.lim.2.2 _ xg
      rcases h.lim.1.compare_eq_l Z.1 k h.wg with rfl|ew|we
      · exact sub _ t
      · exact sub _ (wo.transitive _ ew _ t)
      have eo := h.lim.1.mem k
      obtain ⟨X,R,l⟩ := layer_ex Z eo (eo.transitive _ we)
      exact h.sub k l _ ((p k l).1.2.2.2.sub _ t)
    rintro ⟨xu,xo⟩
    obtain ⟨_,_,_,d,l,a⟩ := (h.points _).mp xu
    exact h.lim.1.transitive _ d _ (((p d l).1.2.2.2 x).mpr ⟨a,xo⟩)


end InfinitaryCombinatorics.Jensen.Fine
