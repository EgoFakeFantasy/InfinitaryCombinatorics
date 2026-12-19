import MorassComposeImage

/-! # Reading a sample in a lower carrier

Compress the tested hulls and any finitely many further points
at once. The lower test at the enlarged seed now applies to the
images, with the same membership relation on the extra points.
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

theoremₛ ActivePred_d.extend (h : ActivePred_d R t X v) (seg : Seg_d R F t) :
    ActivePred_d R F X v := by
  obtain ⟨e,et,on',p⟩ := h
  refine ⟨e,seg.1 _ et,on',?_⟩
  intro z
  rw [p z]
  exact ⟨fun m => ⟨seg.1 _ m.1,m.2⟩,fun m => ⟨seg.2 e et z m.1 m.2,m.2⟩⟩

namespace ContinuousRun
variable (run : ContinuousRun Z ω T A κ β U L B W E s p i X a Y)
include run

theoremₛ sample (test : Sample_d (pairs Z) ω κ U W s Y v q)
    (g : Hull_d U B v κ q q G) (k : Hull_d U B v a q q K)
    (fd : Finite_d (pairs Z) ω d) (dy : M.MemberSubset d Y) :
    ∃ H V f P Q, Mc_iso_d H V f ∧ Copies_d f G P ∧ Copies_d f K Q ∧
      InsideResponse_d V Y P Q ∧
      ∀ z, M.mem z d → ∃ y, M.mem y Y ∧ Rd_entry_d z y f := by
  have hw := run.arc.hw
  obtain ⟨⟨e,es,⟨u,b,rule,uy⟩,pred⟩,fq,qu,qy,kq⟩ := test
  have fu := (run.toEnlargement.src.top.read es rule).2.2.1
  obtainₛ m, add := ⟪q ∪ u⟫
  obtainₛ n, put := ⟪m ∪ d⟫
  have my : M.MemberSubset m Y := fun _ l => ((add _).mp l).elim (qy _) (uy _)
  have ny : M.MemberSubset n Y := fun _ l => ((put _).mp l).elim (my _) (dy _)
  have fm := ZF.finite_union_l (pairs Z) Z hw fq fu add
  obtain ⟨w,H,J,η,V,N,D,R,F,t,f,A',ew,ws,nj,sub,lens⟩ :=
    run.reduce es (ZF.finite_union_l (pairs Z) Z hw fm fd put) ny
  have mj : M.MemberSubset m J := fun _ l => nj _ ((put _).mpr (.inl l))
  have pred' : Pred_d W w e v := by
    intro z
    rw [pred z]
    exact ⟨fun l => ⟨ws.2 _ ew _ l.1 l.2,l.2⟩,fun l => ⟨ws.1 _ l.1,l.2⟩⟩
  have here : Sample_d (pairs Z) ω κ U W w J v q :=
    ⟨⟨e,ew,⟨u,b,rule,fun _ l => mj _ ((add _).mpr (.inr l))⟩,pred'⟩,
      fq,qu,fun _ l => mj _ ((add _).mpr (.inl l)),kq⟩
  have ctx := lens.map
  obtain ⟨r,o,a',pr,cp⟩ := ctx.forward_sample lens.image here
  obtain ⟨P,hp,p'⟩ := ctx.image pr (sub_id _) cp g
  obtain ⟨Q,hq,q'⟩ := ctx.image pr run.ak cp k
  have vy := run.toEnlargement.sub _ lens.vx
  have vu := run.hull.1 _ vy
  obtain ⟨_,⟨_,l⟩,base,_⟩ := run.arc.read.mp run.loc.1
  have floor := base.closed hw l run.hull.1 run.hull.2.1.2.2.2.1
  have hy := carrier_index hw lens.layer floor vu vy
  have kv := (ctx.iso.function.bound_l ctx.ki).2
  have kh := ((lens.layer.stage hw).2.2.2 _).mpr ⟨kv,run.kl.1⟩
  have low := run.branches.2.1 η lens.hb hy kh _ _ _ _ _ lens.layer lens.level
  have sam : Sample_d (pairs Z) ω κ V R F Y r o :=
    ⟨(a'.1.mono sub).extend lens.seg,a'.2.1,a'.2.2.1,sub_comp a'.2.2.2.1 sub,a'.2.2.2.2⟩
  refine ⟨H,V,f,P,Q,ctx.iso,hp,hq,low.2 _ _ sam P Q p' q',?_⟩
  intro z zd
  obtain ⟨y,ya,e⟩ := lens.image.1 _ (nj _ ((put _).mpr (.inr zd)))
  exact ⟨y,sub _ ya,e⟩

end ContinuousRun

end InfinitaryCombinatorics.Jensen.Morass
