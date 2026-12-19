import MorassSplice

/-! # The successor row in the model

The chosen cut is part of the output specification. Width and
straightening are preserved when the row is attached.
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

namespace Splicing
variable (ctx : Splicing Z D h k d u w f s)
include ctx

theoremₛ registry : ∃ A, ∀ i t, Rd_entry_d i t A ↔ Splice_d D k w f s i t := by
  let I := pairs Z
  obtain ⟨W,bb⟩ := path_bound Z D
  obtainₛ B, cart := ⟪W × w⟫ using I
  obtainₛ C, pow := ⟪𝒫(B)⟫
  obtainₛ U, add := ⟪h ∪ C⟫
  obtainₛ A, _rel, read := ⟪i, t ∈ U | Splice_d(D,k,w,f,s,i,t)⟫ using I
  refine ⟨A,fun i t => (read i t).trans ⟨fun m => m.2.2,fun r => ?_⟩⟩
  refine ⟨(add i).mpr (.inl (ctx.idx r)),(add t).mpr (.inr ((pow t).mpr ?_)),r⟩
  obtain ⟨v,E,c⟩ := ctx.cell (ctx.idx r)
  intro z zt
  obtain ⟨x,xu,y,yw,p⟩ := (ctx.arrow_of c r).fn.1 _ zt
  exact (cart _).mpr ⟨x,bb i x ⟨v,E,c,xu⟩,y,yw,p⟩

theoremₛ build : ∃ A, Row_d D h w A ∧
    ∀ i t, Rd_entry_d i t A ↔ Splice_d D k w f s i t := by
  obtain ⟨A,read⟩ := ctx.registry
  have e t := (read k t).trans (terminal Z t)
  have mf := (e f).mpr (.inl rfl)
  have ms := (e s).mpr (.inr rfl)
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  refine ⟨A,⟨ctx.split.ord,⟨u,ctx.split.larger⟩,fun r => (r k ctx.kh).elim,
    ?_,?_,?_,?_,?_⟩,read⟩
  · exact fun _ _ _ _ c _ a => ctx.arrow_of c ((read _ _).mp a)
  · intro j jh v B c i ij
    constructor
    · intro g t a b
      obtain ⟨p,r,m⟩ := ctx.pre ⟨ij,v,B,c,a⟩ ((read _ _).mp b)
      exact ⟨p,(read _ _).mpr r,m⟩
    intro p a
    obtain ⟨g,t,m,r,l⟩ := ctx.factor_at ij jh ((read _ _).mp a)
    exact ⟨g,t,ctx.entry jh c m,(read _ _).mpr r,l⟩
  · intro j jh v B c sj
    have eq : j = k := by
      rcases pred_cases Z ctx.succ jh with eq|jk
      · exact eq
      rcases pred_cases Z sj ctx.kh with eq|kj
      · exact eq.symm
      exact (ir _ ((ctx.ord.mem jh).transitive _ kj _ jk)).elim
    subst j
    obtain ⟨_,b⟩ := ctx.src
    obtain ⟨rfl,_⟩ := ctx.diag.1.eq ctx.kh c b
    exact ⟨f,s,mf,ctx.split.fixed,ms,
      ⟨d,ctx.split.cut,ctx.split.low,_,ctx.split.jump,ir _⟩,fun t => (e t).mp⟩
  · intro lim
    obtain ⟨j,jh,kj⟩ := lim.2.2 _ ctx.kh
    rcases pred_cases Z ctx.succ jh with rfl|jk
    · exact (ir _ kj).elim
    exact (ir _ ((ctx.ord.mem ctx.kh).transitive _ jk _ kj)).elim
  intro _ _ y yw
  by_cases yu : M.mem y u
  · exact ⟨k,ctx.kh,f,y,mf,ctx.split.fixed _ yu⟩
  obtain ⟨x,xy⟩ := ctx.split.onto y yw yu
  exact ⟨k,ctx.kh,s,x,ms,xy⟩
end Splicing

theoremₛ Append_d.straight (a : Append_d D h E w A)
    (past : Straighten_d D h) : Straighten_d E h := by
  rintro j jh i x z ⟨g,⟨ij,_,_,c,r⟩,xz⟩
  obtain ⟨f,⟨_,_,_,b,e⟩,m,s⟩ := past j jh i x z
    ⟨g,⟨ij,_,_,(a.1 _ jh _ _).mp c,r⟩,xz⟩
  exact ⟨f,⟨ij,_,_,(a.1 _ jh _ _).mpr b,e⟩,m,s⟩

theoremₛ Stage.successor (ctx : Stage Z D h) (base : Base Z ω κ)
    (s : M.SuccessorOf h k) (t : M.SuccessorOf l h)
    (width : NarrowLevels_d D h κ)
    (c : Cell_d D k u B) (du : M.mem d u) :
    ∃ E w A g, Append_d D h E w A ∧ Stage Z E l ∧ NarrowLevels_d E l κ ∧
      (Straighten_d D h → Straighten_d E l) ∧ Map_d E k h g ∧ Fixed_d d g ∧ Rd_entry_d d u g ∧ M.mem u w := by
  obtain ⟨w,wk,f,g,b⟩ := base.split (width k s.predecessor_mem _ _ c) du
  have sp : Splicing Z D h k d u w f g := ⟨ctx,s,⟨B,c⟩,b⟩
  obtain ⟨A,row,read⟩ := sp.build
  obtain ⟨E,a⟩ := append_row Z D h w A
  have stage := a.stage ctx row t
  refine ⟨E,w,A,g,a,stage,?_,fun past => stage.straighten_succ t s (a.straight past),
    ⟨sp.kh,w,A,a.last,(read _ _).mpr (.inl ⟨rfl,.inr rfl⟩)⟩,b.low,b.jump,b.larger⟩
  intro j jl v C e
  rcases pred_cases Z t jl with rfl|jh
  · exact ((a.2 _ _).mp e).1.symm ▸ wk
  exact width _ jh _ _ ((a.1 _ jh _ _).mp e)

end InfinitaryCombinatorics.Jensen.Morass
