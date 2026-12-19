import MorassContinuousRow

/-! # Interval filling at the direct cuts

For a successor predecessor, factor the straight map through the
level being tested. Below the penultimate mark use the older
interval condition. The remaining interval is straight.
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

theoremₛ Stage.next_stall (ctx : Stage Z D n) (hn : M.mem h n)
    (st : Straighten_d D n) (prep : Prepared_d G D h S) (law : NodeLaws_d G h)
    (c : Cell_d D h w A) (ih : M.mem i h)
    (ka : Located_d S i x k a) (m : Recorded_d G i h g)
    (xy : Rd_entry_d x y g) (fn : SingleValued_d g)
    (rank : Arrow_d y w F) (lift : LiftsInto_d G D S h h F)
    (stall : StallInto_d G D h S h F) (sx : M.SuccessorOf x t) :
    ∃ d, M.mem d w ∧ CutLift_d D S F h i k g x y a d ∧ StallsAt_d G D S h i k g x a d := by
  obtain ⟨d,dw,cut,z,b,v,p,tz,kb,zv,mp,bv,ad,r⟩ :=
    ctx.next_cut_record hn st prep law c ih ka m xy fn rank lift sx
  refine ⟨d,dw,cut,?_⟩
  intro l lx o u lo ku s sh ks no f j mf aj sj
  have sn := ctx.down hn sh
  obtain ⟨q,e,mq,me,prod⟩ := ctx.factor hn ks sh mp
  obtain ⟨j',aj',jd⟩ := ctx.mid hn mq me mp prod ad
  obtain rfl := ctx.uniq hn ⟨e,me,jd⟩ sj
  obtain ⟨b',bb,bv'⟩ := ctx.mid hn mq me mp prod bv
  have straight := r.factor ctx hn mq me mp prod bb bv
  have tail := straight.fills ctx sn mq bb a
  apply Filled_d.share _ ctx sn mq mf aj' aj ((prep.1.order ih ku ka).1.mp lx)
  rcases pred_cases Z sx lx with rfl|lt
  · obtain rfl := (prep.1.order ih ku kb).2.mp rfl
    exact tail
  have head := stall _ ih _ _ _ _ _ _ _ _ _ m tz lt lo kb ku zv _ sh ks no _ _ mq bb ⟨e,me,bv'⟩
  exact head.concat tail ctx sn mq (prep.1.place ih kb).2.2

theoremₛ DirectCut_d.with_stall (cut : DirectCut_d G h y)
    (ctx : Stage Z D r) (hr : M.mem h r) (st : Straighten_d D r)
    (prep : Prepared_d G D h S) (gaps : ComparisonGaps_d G D h S)
    (law : NodeLaws_d G h) (agree : NodeAgreement_d G h)
    (c : Cell_d D h u A) (o : M.IsOrdinal y)
    (rank : Arrow_d y u F) (lift : LiftsInto_d G D S h h F)
    (old : StallBelow_d G D h S) (stall : StallInto_d G D h S h F) :
    ∃ d, M.mem d u ∧ ReadyCut_d G D S h F y d ∧ StallCut_d G D h S y d := by
  rcases cut with nil|⟨i,x,g,src,fn,cases⟩
  · obtain ⟨d,du⟩ := (ctx.row hr c).2.1
    refine ⟨d,du,?_,?_⟩ <;> intro i ih f x _ _ m e <;> exact (nil ⟨i,ih,x,f,m,e⟩).elim
  have ih := src.1
  have m := src.2.1
  have xy := src.2.2.1
  obtain ⟨k,a,ka⟩ := prep.2.2.2 _ ih _ _ ⟨g,m,xy⟩
  have one : ∃ d, M.mem d u ∧ CutLift_d D S F h i k g x y a d ∧ StallsAt_d G D S h i k g x a d := by
    rcases cases with zero|⟨t,s⟩|b
    · obtain ⟨d,du,l⟩ := ctx.first_cut hr (ctx.straight_includes st) prep.1 c ih ka zero F g y
      exact ⟨d,du,l,fun _ tx => (zero _ tx).elim⟩
    · exact ctx.next_stall hr st prep law c ih ka m xy fn rank lift stall s
    obtain ⟨d,du,l,z,f,mf,xz,zd,pref⟩ := b.cut_record o rank lift ih ka
    refine ⟨d,du,l,?_⟩
    intro t tx p c' tp kc
    exact stall _ ih _ _ _ _ _ _ _ _ _ mf xz tx (pref _ tx _ tp) ka kc zd
  obtain ⟨d,du,l,b⟩ := one
  refine ⟨d,du,l.ready ctx hr prep gaps law agree src ka,b.all ctx hr prep old law agree src ka ?_⟩
  obtain ⟨f,mf,ad,_⟩ := l
  exact ⟨f,mf,ad⟩

end InfinitaryCombinatorics.Jensen.Morass
