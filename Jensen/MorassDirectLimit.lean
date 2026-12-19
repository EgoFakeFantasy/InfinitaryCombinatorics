import MorassUnion

/-! # Appending the direct limit of the inclusions

To compare two old maps, move both to a common later row and
finish with the inclusion. To factor a map through a specified row,
first move beyond that row.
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

namespace UnionRow
variable (ctx : UnionRow Z D h w)
include ctx

theoremₛ at_registry (read : ∀ i f, Rd_entry_d i f A ↔ OldMap_d D h i f) :
    Row_d D h w A ∧ Includes_d D h A := by
  have fixed {i u B} (ih : M.mem i h) (c : Cell_d D i u B) :
      ∃ f, Rd_entry_d i f A ∧ Fixed_d u f := by
    obtain ⟨j,jh,ij⟩ := ctx.lim.2.2 _ ih
    obtain ⟨f,m,s⟩ := ctx.fixed_map ctx.inc jh ij c
    exact ⟨f,(read _ _).mpr ⟨j,jh,m⟩,s⟩
  obtain ⟨l,lh⟩ := ctx.lim.2.1
  obtain ⟨_,_,cl⟩ := ctx.cell lh
  obtain ⟨x,xl⟩ := (ctx.row lh cl).2.1
  refine ⟨⟨ctx.wo,⟨x,ctx.sub lh cl _ xl⟩,fun zero => (zero l lh).elim,
    ?_,?_,?_,?_,?_⟩,fun _ ih _ _ c => fixed ih c⟩
  · intro i ih u B c f m
    obtain ⟨j,jh,b⟩ := (read _ _).mp m
    obtain ⟨_,_,d⟩ := ctx.cell jh
    exact (ctx.arrow jh c d b).enlarge (ctx.sub jh d)
  · intro j jh v C c i ij
    constructor
    · intro f g a b
      obtain ⟨k,kh,m⟩ := (read _ _).mp b
      obtain ⟨t,n,p⟩ := ctx.compose kh ⟨ij,v,C,c,a⟩ m
      exact ⟨t,(read _ _).mpr ⟨k,kh,n⟩,p⟩
    intro f a
    obtain ⟨k,kh,m⟩ := (read _ _).mp a
    obtain ⟨r,rh,jr,kr⟩ := ctx.above jh kh
    obtain ⟨p,q,b,d,t⟩ := ctx.factor rh ij jr (ctx.raise_map ctx.inc rh kr m)
    exact ⟨p,q,ctx.entry jh c b,(read _ _).mpr ⟨r,rh,d⟩,t⟩
  · intro i ih _ _ _ s
    obtain ⟨j,jh,ij⟩ := ctx.lim.2.2 _ ih
    rcases pred_cases Z s jh with rfl|ji
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ij).elim
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((ctx.ord.mem ih).transitive _ ji _ ij)).elim
  · intro _ i ih f g a b
    obtain ⟨j,jh,m⟩ := (read _ _).mp a
    obtain ⟨k,kh,n⟩ := (read _ _).mp b
    obtain ⟨r,rh,jr,kr⟩ := ctx.above jh kh
    have p := ctx.raise_map ctx.inc rh jr m
    have q := ctx.raise_map ctx.inc rh kr n
    obtain ⟨v,C,c⟩ := ctx.cell rh
    obtain ⟨t,e,s⟩ := fixed rh c
    have prod {g} (d : Map_d D i r g) : Product_d g t g := by
      intro x y z xy yz
      have yv := ctx.point rh c (ctx.bounds rh d xy).2
      obtain ⟨_,hh,u⟩ := (read _ _).mp e
      have eq := ctx.value hh u (s _ yv) yz
      exact eq ▸ xy
    exact ⟨r,rh,p.1,v,C,t,f,g,c,e,ctx.entry rh c p,ctx.entry rh c q,prod p,prod q⟩
  intro _ _ y yw
  obtain ⟨i,ih,u,B,c,yu⟩ := (ctx.read _).mp yw
  obtain ⟨f,m,s⟩ := fixed ih c
  exact ⟨i,ih,f,y,m,s _ yu⟩

theoremₛ build : ∃ A, Row_d D h w A ∧ Includes_d D h A := by
  obtain ⟨A,read⟩ := ctx.registry
  exact ⟨A,ctx.at_registry read⟩

end UnionRow

end InfinitaryCombinatorics.Jensen.Morass
