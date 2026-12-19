import MorassSlideOrder

/-! # The well-order above a last mark

A previous well-ordered initial part need only contain the reference
path. Above it the no-gap argument reduces finding a least path to
finding a least coordinate at a single row.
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

set_predicate Slides_d / slides_m (D h q P) in M :=
  ⟪∀ p, p ∈ P ↔ (Path_d(D,h,p) ∧ ∃ i x, Slide_d(D,q,p,i,x))⟫

theoremₛ slides_ex (Z : M.Models ZF) (D h q : M.Domain) :
    ∃ P, Slides_d D h q P := by
  obtain ⟨W,all⟩ := path_set Z D h
  obtainₛ P,read := ⟪p ∈ W | ∃ i x, Slide_d(D,q,p,i,x)⟫
  exact ⟨P,fun p => (read p).trans (and_congr_left' (all p))⟩

namespace Slides_d
variable (slides : Slides_d D h q P)
include slides

theoremₛ path (mp : M.mem p P) : Path_d D h p := ((slides p).mp mp).1

theoremₛ contains (ctx : Limit Z D h) (hq : Path_d D h q) : M.mem q P := by
  obtain ⟨i,ih⟩ := ctx.lim.2.1
  obtain ⟨x,ix⟩ := hq.get ih
  exact (slides q).mpr ⟨hq,i,x,(self_shadow D ix).slide ctx.toStage hq⟩

theoremₛ closed (ctx : Limit Z D h) (hq : Path_d D h q) (st : Straighten_d D h)
    (mp : M.mem p P) (hr : Path_d D h r) (rp : Below_d D r p) : M.mem r P := by
  obtain ⟨hp,i,x,s⟩ := (slides _).mp mp
  obtain ⟨j,_,_,b⟩ := rp
  obtain ⟨k,kh,ik,jk⟩ := ctx.above (hp.idx s.1) (hr.idx b.1)
  obtain ⟨_,ku⟩ := hp.get kh
  obtain ⟨v,kv⟩ := hr.get kh
  have d := s.later ctx.toStage hq hp st ik ku
  exact (slides _).mpr ⟨hr,k,v,d.lower ctx.toStage hp hr (b.later ctx.toStage hr hp jk kv ku)⟩

theoremₛ compare (ctx : Limit Z D h) (hq : Path_d D h q) (st : Straighten_d D h)
    (mp : M.mem p P) (mr : M.mem r P) : p = r ∨ Below_d D p r ∨ Below_d D r p := by
  obtain ⟨hp,i,x,s⟩ := (slides _).mp mp
  obtain ⟨hr,j,y,t⟩ := (slides _).mp mr
  obtain ⟨k,kh,ik,jk⟩ := ctx.above (hp.idx s.1) (hr.idx t.1)
  obtain ⟨u,ku⟩ := hp.get kh
  obtain ⟨v,kv⟩ := hr.get kh
  have d := s.later ctx.toStage hq hp st ik ku
  have e := t.later ctx.toStage hq hr st jk kv
  obtain ⟨w,B,c,uw⟩ := hp.point ku
  rcases (ctx.row kh c).1.compare_eq_l Z.1 uw (ctx.point kh c (hr.point kv)) with rfl|l|l
  · exact .inl (d.unique e ctx hq hp hr st)
  · exact .inr (.inl (d.ray e hq hp st l).below)
  exact .inr (.inr (e.ray d hq hr st l).below)

theoremₛ line (old : Line Z D h W) (mq : M.mem q W)
    (st : Straighten_d D h) : Line Z D h P := by
  have ctx := old.toLimit
  have hq := old.path mq
  have qp := slides.contains ctx hq
  refine ⟨ctx,⟨q,qp⟩,fun {_} => slides.path,fun {_ _} => slides.closed ctx hq st,
    fun {_ _} => slides.compare ctx hq st,?_⟩
  intro A sub ne
  by_cases hit : ∃ p, M.mem p A ∧ M.mem p W
  · obtainₛ B,read := ⟪p ∈ A | p ∈ W⟫
    obtain ⟨p,pa,pw⟩ := hit
    obtain ⟨t,bt,m⟩ := old.least B (fun _ e => ((read _).mp e).2)
      ⟨p,(read _).mpr ⟨pa,pw⟩⟩
    obtain ⟨ta,tw⟩ := (read _).mp bt
    refine ⟨t,ta,?_⟩
    intro r ra
    rcases slides.compare ctx hq st (sub _ ta) (sub _ ra) with e|l|l
    · exact .inl e
    · exact .inr l
    exact m _ ((read _).mpr ⟨ra,old.closed tw (slides.path (sub _ ra)) l⟩)
  have above {r} (ra : M.mem r A) : Below_d D q r := by
    rcases slides.compare ctx hq st qp (sub _ ra) with rfl|l|l
    · exact (hit ⟨_,ra,mq⟩).elim
    · exact l
    exact (hit ⟨_,ra,old.closed mq (slides.path (sub _ ra)) l⟩).elim
  obtain ⟨p,pa⟩ := ne
  obtain ⟨hp,i,x,s⟩ := (slides _).mp (sub _ pa)
  obtain ⟨w,B,c,xw⟩ := hp.point s.1
  obtainₛ S,read := ⟪y ∈ w | ∃ t ∈ A, Slide_d(D,q,t,i,y)⟫
  obtain ⟨y,ys,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨x,(read x).mpr ⟨xw,p,pa,s⟩⟩
  obtain ⟨yw,t,ta,b⟩ := (read _).mp ys
  refine ⟨t,ta,?_⟩
  intro r ra
  rcases slides.compare ctx hq st (sub _ ta) (sub _ ra) with e|l|l
  · exact .inl e
  · exact .inr l
  have ht := slides.path (sub _ ta)
  have hr := slides.path (sub _ ra)
  obtain ⟨z,zy,d⟩ := b.pull ctx hq ht hr st (above ra) l
  have zw := (ctx.row (hp.idx s.1) c).1.transitive _ yw _ zy
  exact (min z ((read z).mpr ⟨zw,r,ra,b.lower ctx.toStage ht hr d⟩) zy).elim

end Slides_d

end InfinitaryCombinatorics.Jensen.Morass
