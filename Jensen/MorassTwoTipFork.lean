import MorassTwoTipTable

/-! # Products and forks in the endpoint diagram

To factor through k, preserve a value below k. For a larger value,
first go to the endpoint k, then carry this endpoint to the desired value.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

namespace TipRows
variable (ctx : TipRows Z D H)
include ctx

theoremₛ triangle (jh : M.mem j H) (cj : Cell_d D j w A) (kj : M.mem k j)
    (ck : Cell_d D k v B) (ik : M.mem i k) : Triangle_d i k B A := by
  have kh := ctx.ord.transitive _ jh _ kj
  have oj := ctx.ord.mem jh
  have ok := oj.mem kj
  have ij := oj.transitive _ kj _ ik
  constructor
  · intro f g p q
    obtain ⟨_,t,it,tk,d⟩ := (ctx.leg kh ck).mp p
    obtain ⟨_,s,ks,sj,e⟩ := (ctx.leg jh cj).mp q
    rcases tk with rfl|tk
    · obtain ⟨_,r,u⟩ := ctx.pick jh cj ij (it.trans ks (sj.ord oj)) sj
      exact ⟨_,r,d.compose Z ok ik e u e.hit⟩
    obtain ⟨_,r,u⟩ := ctx.pick jh cj ij it (.inr (oj.transitive _ kj _ tk))
    exact ⟨_,r,d.compose Z ok ik e u (e.fix _ tk)⟩
  intro h r
  obtain ⟨_,t,it,tj,u⟩ := (ctx.leg jh cj).mp r
  by_cases kt : Le_d k t
  · obtain ⟨_,p,d⟩ := ctx.pick kh ck ik (.inr ik) (.inl rfl)
    obtain ⟨_,q,e⟩ := ctx.pick jh cj kj kt tj
    exact ⟨_,_,p,q,d.compose Z ok ik e u e.hit⟩
  have tk := Le_d.lt_of_not_rev Z (tj.ord oj) ok kt
  obtain ⟨_,p,d⟩ := ctx.pick kh ck ik it (.inr tk)
  obtain ⟨_,q,e⟩ := ctx.pick jh cj kj (.inl rfl) (.inr kj)
  exact ⟨_,_,p,q,d.compose Z ok ik e u (e.fix _ tk)⟩

theoremₛ fork (jh : M.mem j H) (cj : Cell_d D j w A) (ci : Cell_d D i u B)
    (s : M.SuccessorOf j i) : Fork_d i u A := by
  have ij := s.predecessor_mem
  have si := (ctx.row (ctx.ord.transitive _ jh _ ij) ci).1
  obtain ⟨_,p,d⟩ := ctx.pick jh cj ij (.inl rfl) (.inr ij)
  obtain ⟨_,q,e⟩ := ctx.pick jh cj ij (.inr ij) (.inl rfl)
  refine ⟨_,_,p,?_,q,⟨i,si.predecessor_mem,e.fix,_,e.hit,?_⟩,?_⟩
  · intro x m
    rcases pred_cases Z si m with rfl|l
    · exact d.hit
    exact d.fix _ l
  · rw [same_successor Z si s]
    exact KP.mem_irrefl_d (ZF.modelsKP Z) _
  intro f l
  obtain ⟨_,t,it,tj,a⟩ := (ctx.leg jh cj).mp l
  rcases tj with rfl|tj
  · exact .inr (a.unique Z e)
  have eq := it.antisymm Z ((ctx.ord.mem jh).mem tj) ((Le_d.pred Z s).mp tj)
  subst t
  exact .inl (a.unique Z d)

theoremₛ cover (jh : M.mem j H) (cj : Cell_d D j w A) (ij : M.mem i j)
    (yw : M.mem y w) : ∃ f x, Rd_entry_d i f A ∧ Rd_entry_d x y f := by
  have yj := (Le_d.pred Z (ctx.row jh cj).1).mp yw
  by_cases iy : Le_d i y
  · obtain ⟨_,p,d⟩ := ctx.pick jh cj ij iy yj
    exact ⟨_,_,p,d.hit⟩
  have oj := ctx.ord.mem jh
  have yi := Le_d.lt_of_not_rev Z (yj.ord oj) (oj.mem ij) iy
  obtain ⟨_,p,d⟩ := ctx.pick jh cj ij (.inl rfl) (.inr ij)
  exact ⟨_,_,p,d.fix _ yi⟩

end TipRows

end InfinitaryCombinatorics.Jensen.MorassTwo
