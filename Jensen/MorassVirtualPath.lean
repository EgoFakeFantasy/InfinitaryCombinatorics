import MorassProjections

/-! # The path before splitting a continuous limit predecessor

The projected images give a cofinal guide. Its path carries all
prescribed strict predecessors and dominates every mark in the
current row by continuity of the comparison.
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

set_predicate ProjectedPoint_d / projectedPoint_m (G D h S i k g x a s v) in M :=
  ⟪∃ f, Projection_d(G,D,h,S,i,k,g,x,s,f) ∧ rd_entry0_sat_l(a,v,f)⟫

set_predicate VirtualPath_d / virtualPath_m (G D h S i k g x a p) in M :=
  ⟪Path_d(D,h,p) ∧ rd_entry0_sat_l(k,a,p) ∧ ∀ s ∈ h,
    ∀ v, ProjectedPoint_d(G,D,h,S,i,k,g,x,a,s,v) → rd_entry0_sat_l(s,v,p)⟫

namespace Fan
variable (fan : Fan Z G D h S y Q i k g x a)
include fan

theoremₛ point : Pt_d D k a := (fan.prep.1.place fan.ih fan.ka).2.2

theoremₛ virtual_path (lim : M.IsLimitOrdinal h) :
    ∃ p, VirtualPath_d G D h S i k g x a p := by
  let I := pairs Z
  obtain ⟨W,bound⟩ := path_bound Z D
  obtainₛ V,add := ⟪h ∪ W⟫
  obtainₛ A,_rel,read := ⟪s, v ∈ V | s ∈ h ∧ ProjectedPoint_d(G,D,h,S,i,k,g,x,a,s,v)⟫ using I
  have e s v : Rd_entry_d s v A ↔ M.mem s h ∧ ProjectedPoint_d G D h S i k g x a s v := by
    refine (read _ _).trans ⟨fun b => b.2.2,fun m => ?_⟩
    obtain ⟨sh,f,d,av⟩ := m
    exact ⟨(add _).mpr (.inl sh),(add _).mpr
      (.inr (bound _ _ (fan.bounds sh d.1 av).2)),sh,f,d,av⟩
  have high (l) (lh : M.mem l h) : ∃ s, M.mem l s ∧ ∃ v, Rd_entry_d s v A := by
    obtain ⟨s,sh,ks,ls⟩ := higher Z lim fan.kh lh
    obtain ⟨f,d⟩ := fan.project sh ks
    obtain ⟨v,av⟩ := fan.toStage.get sh d.1 fan.point
    exact ⟨s,ls,v,(e _ _).mpr ⟨sh,f,d,av⟩⟩
  have guide : Guide Z D h A := by
    refine ⟨fan.toStage,?_,high,?_⟩
    · intro s v p
      obtain ⟨sh,_,b,av⟩ := (e _ _).mp p
      exact ⟨sh,(fan.bounds sh b.1 av).2⟩
    intro s v l w sl sv lw
    obtain ⟨_,_,b,av⟩ := (e _ _).mp sv
    obtain ⟨lh,_,d,aw⟩ := (e _ _).mp lw
    obtain ⟨f,m,c⟩ := fan.factor_projection b d sl
    obtain ⟨v',av',vw⟩ := fan.mid lh b.1 m d.1 c aw
    exact ⟨f,m,fan.value (fan.down lh sl) b.1 av' av ▸ vw⟩
  obtain ⟨p,hp,hit⟩ := guide.path
  obtain ⟨s,ks,v,sv⟩ := high k fan.kh
  obtain ⟨sh,f,d,av⟩ := (e _ _).mp sv
  obtain ⟨b,kb⟩ := hp.get fan.kh
  have ba := fan.uniq sh (hp.edge ks kb (hit _ _ sv)) ⟨f,d.1,av⟩
  exact ⟨p,hp,ba ▸ kb,fun s sh v m => hit _ _ ((e _ _).mpr ⟨sh,m⟩)⟩

theoremₛ virtual_image (vp : VirtualPath_d G D h S i k g x a p)
    (d : Projection_d G D h S i k g x s f) (sv : Rd_entry_d s v p) :
    Rd_entry_d a v f := by
  have sh := vp.1.idx sv
  obtain ⟨w,aw⟩ := fan.toStage.get sh d.1 fan.point
  exact vp.1.eq (vp.2.2 _ sh _ ⟨f,d,aw⟩) sv ▸ aw

theoremₛ virtual_ray (vp : VirtualPath_d G D h S i k g x a p)
    (tx : M.mem t x) (tz : Rd_entry_d t z g) (kd : Located_d S i t k d)
    (r₀ : Thread_d G D h S z r) : Ray_d D r p k d a := by
  refine ⟨r₀.2 _ _ ⟨i,fan.ih,t,⟨g,fan.recd,tz⟩,kd⟩,vp.2.1,
    (fan.prep.1.order fan.ih kd fan.ka).1.mp tx,?_⟩
  intro s u v ks su sv
  obtain ⟨f,e⟩ := fan.project (vp.1.idx sv) ks
  have pin : AnchorAt_d G D h S i k g s t z d r u := ⟨tz,kd,r₀,su⟩
  exact ⟨f,e.1,fan.carry e tx pin,fan.virtual_image vp e sv⟩

theoremₛ virtual_above (vp : VirtualPath_d G D h S i k g x a p)
    (lim : M.IsLimitOrdinal h) (mr : M.mem r Q) : Below_d D r p := by
  have ctx : Limit Z D h := ⟨fan.toStage,lim⟩
  obtain ⟨w,wy,r₀⟩ := fan.read mr
  obtain ⟨t,tx,z,zy,tz,wz⟩ := fan.cofinal _ wy
  obtain ⟨_,kd⟩ := fan.locate tz
  obtain ⟨q,_,q₀⟩ := fan.get zy
  exact ctx.trans r₀.1 q₀.1 vp.1 (fan.lt zy wz r₀ q₀) (fan.virtual_ray vp tx tz kd q₀).below

end Fan

end InfinitaryCombinatorics.Jensen.Morass
