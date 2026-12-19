import MorassVirtualChain

/-! # Straight gates at and above the old marks

Below a mark, use its first recurrent jump. For paths above all old
marks, synchronize a pause of the projected path with the requested
slide. Between the marks and the new endpoint use pullback at the
last source. Above the endpoint use convexity of slides.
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

namespace Fan
variable (fan : Fan Z G D h S y Q i k g x a)
include fan

theoremₛ virtual_clear (lim : M.IsLimitOrdinal h)
    (vp : VirtualPath_d G D h S i k g x a p) (kj : M.mem k j)
    (hr : Path_d D h r) (fresh : ¬ ∃ q, M.mem q Q ∧ Below_d D r q)
    (ht : Path_d D h t) (st : Slide_d D p t j u) (pt : Ray_d D p t j b u) :
    ClearAbove D h t r j u := by
  have ctx : Limit Z D h := ⟨fan.toStage,lim⟩
  intro v w c hv hw wt rv vw
  have vt := ctx.trans hv hw ht vw wt.below
  rcases ctx.compare hv vp.1 ht vt pt.below with rfl|e|e
  · exact ⟨_,pt.shadow⟩
  · have none (q) (mq : M.mem q Q) (vq : UnderPath_d D v q) : False := by
      rcases vq with rfl|l
      · exact fresh ⟨_,mq,rv⟩
      exact fresh ⟨_,mq,ctx.trans hr hv (fan.path mq) rv l⟩
    obtain ⟨_,ray⟩ := fan.virtual_pull vp lim hv e none
    obtain ⟨_,jv⟩ := hv.get (vp.1.idx pt.1)
    have d := ray.later fan.toStage hv vp.1 kj jv pt.1
    exact ⟨_,(d.chain pt fan.toStage vp.1 ht).shadow⟩
  obtain ⟨_,_,d⟩ := st.pull ctx vp.1 ht hv fan.straight e vt
  exact ⟨_,d.shadow⟩

theoremₛ virtual_room (lim : M.IsLimitOrdinal h)
    (vp : VirtualPath_d G D h S i k g x a p) (slides : Slides_d D h p P)
    (sub : M.MemberSubset Q P) (jump : RecurrentJumps_d D h Q)
    (pauses : Pauses_d D h p) : StraightRoom D h P := by
  have ctx : Limit Z D h := ⟨fan.toStage,lim⟩
  have inc := fan.straight_includes fan.straight
  intro r l z mr lz
  obtain ⟨hr,o,_,s⟩ := (slides _).mp mr
  by_cases cut : ∃ q, M.mem q Q ∧ Below_d D r q
  · exact fan.chain.recurrent_below ctx fan.ordered jump inc fan.straight sub hr lz cut
  obtain ⟨n,nh,ln,on'⟩ := ctx.above (hr.idx lz) (hr.idx s.1)
  obtain ⟨m,mh,nm,km⟩ := ctx.above nh fan.kh
  obtain ⟨d,dh,md,j,jh,dj,u,B,b,c,ju,db,jb⟩ := pauses _ mh
  have nd := fan.earlier dh md nm
  have ld := fan.earlier dh nd ln
  have kj := fan.earlier jh dj (fan.earlier dh md km)
  obtain ⟨f,mf,fix⟩ := fan.fixed_map inc jh dj c
  obtain ⟨_,_,e⟩ := fan.cell jh
  have bu := fan.toStage.point dh c (vp.1.point db)
  have along : Along_d D p d j f :=
    ⟨mf,b,b,db,jb,fix _ bu,fix.straight (fan.arrow jh c e mf) (fan.row dh c).1 b⟩
  obtain ⟨v,dv⟩ := hr.get dh
  obtain ⟨_,jw⟩ := hr.get jh
  have vu := fan.toStage.point dh c (hr.point dv)
  have slide := s.later fan.toStage vp.1 hr fan.straight (fan.earlier dh nd on') dv
  have eq := fan.value jh mf (slide.2 _ _ _ jw along) (fix _ vu)
  have jr := slide.later fan.toStage vp.1 hr fan.straight dj (eq ▸ jw : Rd_entry_d j v r)
  obtain ⟨t,ht,b'⟩ := vp.1.slide ctx fan.straight jh ju
  have jp := (self_shadow D jb).slide fan.toStage vp.1
  obtain ⟨g,mg,zv,sg⟩ := fan.straight d dh _ _ _ (hr.edge ld lz dv)
  exact ⟨j,t,u,v,g,(slides _).mpr ⟨ht,j,u,b'⟩,b'.1,(jr.ray b' vp.1 hr fan.straight vu).shadow,
    fan.raise_map inc jh dj mg,zv,fun _ _ a' => fan.toStage.point dh c (fan.bounds dh mg a').2,
    sg,fan.virtual_clear lim vp kj hr cut ht b' (jp.ray b' vp.1 vp.1 fan.straight bu)⟩

end Fan

end InfinitaryCombinatorics.Jensen.Morass
