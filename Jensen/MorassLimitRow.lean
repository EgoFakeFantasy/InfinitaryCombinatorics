import MorassRoom

/-! # The limit row and its factorization laws

A common intermediate map works because the two endpoints are
comparable and can be viewed in a single closed prefix. To factor at
a prescribed row, move beyond it first and use the old triangle law.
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

namespace Extension
variable (ctx : Extension Z D h P T w)
include ctx

theoremₛ split (r : Gate_d D h P T w i f) (jh : M.mem j h) (ij : M.mem i j) :
    ∃ a b, Map_d D i j a ∧ Gate_d D h P T w j b ∧ Product_d a b f := by
  obtain ⟨_,_,_,v⟩ := r
  obtain ⟨k,kh,jk,lk⟩ := ctx.above jh v.jh
  obtain ⟨_,u⟩ := v.move ctx.toNumbered kh lk
  obtain ⟨a,d,ma,md,c⟩ := ctx.toStage.factor kh ij jk u.map
  obtain ⟨_,kx⟩ := (ctx.path u.mq).get kh
  obtain ⟨_,qy⟩ := ctx.image u.mq
  obtain ⟨_,mt,xy⟩ := ctx.hit kx qy
  have s := u.through ctx.toNumbered mt kx qy xy
  obtain ⟨b,mb,p⟩ := mt.pre ctx.toNumbered md
  refine ⟨a,b,ma,mb,?_⟩
  intro l m n lm mn
  obtain ⟨z,mz⟩ := ctx.get kh md (ctx.bounds jh ma lm).2
  obtain ⟨_,_,e⟩ := ctx.cell kh
  obtain ⟨y,zy⟩ := (mt.arrow ctx.toNumbered e).get
    (ctx.point kh e (ctx.bounds kh md mz).2)
  obtain ⟨_,_,e'⟩ := ctx.cell jh
  exact (mb.arrow ctx.toNumbered e').eq (p _ _ _ mz zy) mn ▸ s _ _ _ (c _ _ _ lm mz) zy

theoremₛ registry : ∃ A, ∀ i f, Rd_entry_d i f A ↔ Gate_d D h P T w i f := by
  let I := pairs Z
  obtain ⟨W,bb⟩ := path_bound Z D
  obtainₛ B, cart := ⟪W × w⟫ using I
  obtainₛ C, pow := ⟪𝒫(B)⟫
  obtainₛ U, add := ⟪h ∪ C⟫
  obtainₛ A, _rel, read := ⟪i, f ∈ U | Gate_d(D,h,P,T,w,i,f)⟫ using I
  refine ⟨A,fun i f => (read i f).trans ⟨fun m => m.2.2,fun r => ?_⟩⟩
  refine ⟨?_,?_,r⟩
  · obtain ⟨_,_,_,v⟩ := r
    exact (add i).mpr (.inl (ctx.down v.jh v.map.1))
  obtain ⟨_,_,_,v⟩ := r
  obtain ⟨u,E,c,fn⟩ := v.2.2.2.1
  apply (add f).mpr
  right
  apply (pow f).mpr
  intro z zf
  obtain ⟨x,xu,y,yw,p⟩ := fn.1 _ zf
  exact (cart _).mpr ⟨x,bb i x ⟨u,E,c,xu⟩,y,yw,p⟩

theoremₛ row_of_registry (read : ∀ i f, Rd_entry_d i f A ↔ Gate_d D h P T w i f) :
    Row_d D h w A := by
  obtain ⟨_,mp⟩ := ctx.inhabited
  obtain ⟨_,px⟩ := ctx.image mp
  refine ⟨ctx.wo,⟨_,ctx.level px⟩,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨i,ih⟩ := ctx.lim.2.1
    exact fun e => (e i ih).elim
  · exact fun _ _ _ _ c _ r => ((read _ _).mp r).arrow ctx.toNumbered c
  · intro j jh u B c i ij
    constructor
    · intro f g mf mg
      obtain ⟨t,r,l⟩ := ((read _ _).mp mg).pre ctx.toNumbered ⟨ij,u,B,c,mf⟩
      exact ⟨t,(read _ _).mpr r,l⟩
    intro f mf
    obtain ⟨a,b,ma,mb,p⟩ := ctx.split ((read _ _).mp mf) jh ij
    exact ⟨a,b,ctx.entry jh c ma,(read _ _).mpr mb,p⟩
  · intro i ih _ _ _ s
    obtain ⟨j,jh,ij⟩ := ctx.lim.2.2 _ ih
    rcases pred_cases Z s jh with rfl|ji
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ij).elim
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((ctx.ord.mem ih).transitive _ ji _ ij)).elim
  · intro _ i _ f g mf mg
    obtain ⟨k,kh,t,a,b,r,ma,mb,s,u⟩ := ctx.joint ((read i f).mp mf) ((read i g).mp mg)
    obtain ⟨_,_,c⟩ := ctx.cell kh
    exact ⟨k,kh,ma.1,_,_,t,a,b,c,(read _ _).mpr r,ctx.entry kh c ma,ctx.entry kh c mb,s,u⟩
  intro i ih y yw
  obtain ⟨_,mq,qy⟩ := ctx.preimage yw
  obtain ⟨x,ix⟩ := (ctx.path mq).get ih
  obtain ⟨f,m,r⟩ := ctx.hit ix qy
  exact ⟨i,ih,f,x,(read _ _).mpr m,r⟩

theoremₛ build : ∃ A, Row_d D h w A ∧
    ∀ i f, Rd_entry_d i f A ↔ Gate_d D h P T w i f := by
  obtain ⟨A,read⟩ := ctx.registry
  exact ⟨A,ctx.row_of_registry read,read⟩

end Extension

end InfinitaryCombinatorics.Jensen.Morass
