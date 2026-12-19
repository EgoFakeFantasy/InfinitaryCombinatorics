import MorassJumpGate

/-! # Straight gates through the upper tail

The previous argument applies below the last mark. On or above it,
start a further slide at a pause. The convexity of slides gives exactly
the missing visibility for the open intervals.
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

theoremₛ Slide_d.clear (s : Slide_d D q r j a)
    (ctx : Limit Z D h) (hq : Path_d D h q) (hp : Path_d D h p)
    (hr : Path_d D h r) (st : Straighten_d D h) (qp : UnderPath_d D q p) :
    ClearAbove D h r p j a := by
  intro v t b hv ht tr pv vt
  have qv : Below_d D q v := by
    rcases qp with rfl|l
    · exact pv
    exact ctx.trans hq hp hv l pv
  obtain ⟨c,_,d⟩ := (s.lower ctx.toStage hr ht tr).pull ctx hq ht hv st qv vt
  exact ⟨c,(d.chain tr ctx.toStage ht hr).shadow⟩

theoremₛ Slides_d.recurrent_room (slides : Slides_d D h q P)
    (ctx : Limit Z D h) (chain : Chain_d D h Q) (ord : OrderedMarks_d D Q)
    (jump : RecurrentJumps_d D h Q) (inc : Inclusions_d D h) (st : Straighten_d D h)
    (sub : M.MemberSubset Q P) (mq : M.mem q Q) (pauses : Pauses_d D h q) :
    StraightRoom D h P := by
  intro p i x mp ix
  obtain ⟨hp,_,_,s⟩ := (slides _).mp mp
  have hq := chain.2.1 _ mq
  by_cases qp : UnderPath_d D q p
  · obtain ⟨k,j,u,B,z,ik,kh,jh,kj,c,ju,kz,a⟩ :=
      pauses.above ctx hq st inc hp s (hp.idx ix)
    obtain ⟨r,hr,b⟩ := hq.slide ctx st jh ju
    obtain ⟨g,mg,xz,sg⟩ := st k kh _ _ _ (hp.edge ik ix kz)
    have zu := ctx.point kh c (hp.point kz)
    exact ⟨j,r,u,z,g,(slides _).mpr ⟨hr,j,u,b⟩,b.1,(a.ray b hq hp st zu).shadow,
      ctx.raise_map inc jh kj mg,xz,fun _ _ e => ctx.point kh c (ctx.bounds kh mg e).2,
      sg,b.clear ctx hq hp hr st qp⟩
  apply chain.recurrent_below ctx ord jump inc st sub hp ix
  rcases slides.compare ctx hq st (sub _ mq) mp with eq|l|l
  · exact (qp (.inl eq)).elim
  · exact (qp (.inr l)).elim
  exact ⟨q,mq,l⟩

theoremₛ Slides_d.straight_room (slides : Slides_d D h q P)
    (ctx : Limit Z D h) (chain : Chain_d D h Q) (ord : OrderedMarks_d D Q)
    (jump : StableJumps_d D h Q) (inc : Inclusions_d D h) (st : Straighten_d D h)
    (sub : M.MemberSubset Q P) (mq : M.mem q Q) (pauses : Pauses_d D h q) :
    StraightRoom D h P :=
  slides.recurrent_room ctx chain ord (jump.recurrent ctx chain) inc st sub mq pauses

end InfinitaryCombinatorics.Jensen.Morass
