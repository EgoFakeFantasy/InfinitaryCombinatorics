import MorassForkConstruction

/-! # All maps into a new successor

Each incoming map is either one of the last two maps or a composite
with one of them. No choice of presentations is stored in the table.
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

set_predicate EndMap_d / endMap_m (f s t) in M :=
  ⟪Same_d(t,f) ∨ Same_d(t,s)⟫

set_predicate Splice_d / splice_m (D k w f s i t) in M :=
  ⟪(Same_d(i,k) ∧ EndMap_d(f,s,t)) ∨
    (∃ u A g l, Cell_d(D,i,u,A) ∧ Map_d(D,i,k,g) ∧ EndMap_d(f,s,l) ∧
      fn0_sat_l(u,w,t) ∧ Product_d(g,l,t))⟫

structure Splicing (Z : M.Models ZF) (D h k d u w f s : M.Domain) : Prop
    extends Stage Z D h where
  succ : M.SuccessorOf h k
  src : ∃ A, Cell_d D k u A
  split : Split M d u w f s

namespace Splicing
variable (ctx : Splicing Z D h k d u w f s)
include ctx

theoremₛ kh : M.mem k h := ctx.succ.predecessor_mem

theoremₛ end_arrow (e : EndMap_d f s t) : Arrow_d u w t := by
  rcases e with rfl|rfl
  · exact ctx.split.first
  exact ctx.split.second

theoremₛ idx (a : Splice_d D k w f s i t) : M.mem i h := by
  rcases a with ⟨rfl,_⟩|⟨_,_,_,_,_,m,_⟩
  · exact ctx.kh
  exact ctx.down ctx.kh m.1

omit ctx in
theoremₛ terminal (Z : M.Models ZF) (t : M.Domain) :
    Splice_d D k w f s k t ↔ EndMap_d f s t := by
  refine ⟨?_,fun e => .inl ⟨rfl,e⟩⟩
  rintro (⟨_,e⟩|⟨_,_,_,_,_,m,_⟩)
  · exact e
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ m.1).elim

theoremₛ arrow_of (c : Cell_d D i v A) (a : Splice_d D k w f s i t) :
    Arrow_d v w t := by
  obtain ⟨_,b⟩ := ctx.src
  rcases a with ⟨rfl,e⟩|⟨_,_,_,_,z,m,e,fn,p⟩
  · obtain ⟨rfl,_⟩ := ctx.diag.1.eq ctx.kh c b
    exact ctx.end_arrow e
  obtain ⟨rfl,rfl⟩ := ctx.diag.1.eq (ctx.down ctx.kh m.1) c z
  exact p.arrow (ctx.arrow ctx.kh c b m) (ctx.end_arrow e) fn

theoremₛ join_end (m : Map_d D i k g) (e : EndMap_d f s l) :
    ∃ t, Splice_d D k w f s i t ∧ Product_d g l t := by
  obtain ⟨_,_,c⟩ := ctx.cell (ctx.down ctx.kh m.1)
  obtain ⟨_,b⟩ := ctx.src
  obtain ⟨t,fn,p⟩ := composite Z (ctx.arrow ctx.kh c b m).fn (ctx.end_arrow e).fn
  exact ⟨t,.inr ⟨_,_,_,_,c,m,e,fn,p⟩,p⟩

theoremₛ legs (ik : M.mem i k) (a : Splice_d D k w f s i t) :
    ∃ g l, Map_d D i k g ∧ EndMap_d f s l ∧ Product_d g l t := by
  rcases a with ⟨rfl,_⟩|⟨_,_,_,_,_,m,e,_,p⟩
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ik).elim
  exact ⟨_,_,m,e,p⟩

theoremₛ pre (m : Map_d D i j g) (a : Splice_d D k w f s j t) :
    ∃ p, Splice_d D k w f s i p ∧ Product_d g t p := by
  rcases pred_cases Z ctx.succ (ctx.idx a) with rfl|jk
  · exact ctx.join_end m ((terminal Z _).mp a)
  obtain ⟨_,_,b,e,l⟩ := ctx.legs jk a
  obtain ⟨_,c,d'⟩ := ctx.compose ctx.kh m b
  obtain ⟨p,r,v⟩ := ctx.join_end c e
  obtain ⟨_,_,jrow⟩ := ctx.cell (ctx.idx a)
  obtain ⟨_,krow⟩ := ctx.src
  exact ⟨p,r,d'.right_assoc v l (ctx.arrow ctx.kh jrow krow b).fn
    (ctx.end_arrow e).fn (ctx.arrow_of jrow a).fn⟩

theoremₛ factor_at (ij : M.mem i j) (jh : M.mem j h) (a : Splice_d D k w f s i t) :
    ∃ m n, Map_d D i j m ∧ Splice_d D k w f s j n ∧ Product_d m n t := by
  rcases pred_cases Z ctx.succ jh with rfl|jk
  · obtain ⟨_,_,b,e,l⟩ := ctx.legs ij a
    exact ⟨_,_,b,(terminal Z _).mpr e,l⟩
  obtain ⟨_,_,b,e,l⟩ := ctx.legs (ctx.earlier ctx.kh jk ij) a
  obtain ⟨_,_,m,n,r⟩ := ctx.factor ctx.kh ij jk b
  obtain ⟨_,p,v⟩ := ctx.join_end n e
  obtain ⟨_,_,jc⟩ := ctx.cell jh
  obtain ⟨_,kc⟩ := ctx.src
  exact ⟨_,_,m,p,r.right_assoc l v (ctx.arrow ctx.kh jc kc n).fn
    (ctx.end_arrow e).fn (ctx.arrow_of jc p).fn⟩

end Splicing

end InfinitaryCombinatorics.Jensen.Morass
