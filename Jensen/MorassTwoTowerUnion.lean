import MorassTwoTowerChain

/-! # The upper rows in the union of a tower chain

Read an upper row in a strictly later pair of tables, so that both
its lower and upper witnesses are available together. Transport it
first along the lower inclusion, then along the upper inclusion.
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


structure TowerUnion (Z : M.Models ZF) (κ R H E T : M.Domain) : Prop where
  chain : TowerChain Z κ R H
  past : KeepsPast_d R H E T
  lim : M.IsLimitOrdinal H

namespace TowerUnion
variable (ctx : TowerUnion Z κ R H E T)
include ctx

theoremₛ view (jh : M.mem j H) :
    ∃ D U N L a, Tower_d (pairs Z) κ D N U L j a ∧ Spans_d D U L ∧ Keeps_d D U j E T := by
  obtain ⟨D,U,c,N,L,a,t,p⟩ := ctx.chain.state _ jh
  exact ⟨D,U,N,L,a,t,p,ctx.past _ jh _ _ c⟩

theoremₛ table : Morass.Table_d T H := by
  constructor
  · intro j jh
    obtain ⟨_,_,_,_,_,⟨_,_,_,_,_,_,_,⟨_,c⟩,_⟩,_,q⟩ := ctx.view jh
    exact ⟨_,_,(q.1 _ (.inl rfl) _ _).mpr c⟩
  intro j jh a A b B t u
  obtain ⟨_,_,_,_,_,⟨_,_,_,_,_,lj,old,_⟩,_,q⟩ := ctx.view jh
  exact old.1.eq lj.predecessor_mem ((q.1 _ (.inl rfl) _ _).mp t)
    ((q.1 _ (.inl rfl) _ _).mp u)

theoremₛ endpoint (jh : M.mem j H) (c : Cell_d T j a A) : M.mem a κ := by
  obtain ⟨_,_,_,_,_,⟨bk,_,_,_,_,lj,old,⟨_,cj⟩,_⟩,_,q⟩ := ctx.view jh
  exact (old.1.eq lj.predecessor_mem cj ((q.1 _ (.inl rfl) _ _).mp c)).1 ▸ bk

theoremₛ light (jh : M.mem j H) : Light_d (pairs Z) κ T j := by
  obtain ⟨_,_,_,_,_,⟨_,_,_,_,_,lj,_,_,_,w⟩,_,q⟩ := ctx.view jh
  exact fun _ _ c => w _ lj.predecessor_mem _ _ ((q.1 _ (.inl rfl) _ _).mp c)

theoremₛ later (jh : M.mem j H) (ok : M.IsOrdinal κ) :
    ∃ k, M.mem j k ∧ M.IsOrdinal k ∧ ∃ U L b B,
      M.mem j L ∧ Stages_d E U L ∧ Spans_d E U k ∧ Append_d U k T b B := by
  obtain ⟨k,kh,jk⟩ := ctx.lim.2.2 _ jh
  obtain ⟨D,U,N,L,b,t,p,q⟩ := ctx.view kh
  have cp := (q.copies t).1
  obtain ⟨bk,nb,_,_,ol,lk,old,⟨B,ck⟩,n,_⟩ := t
  have low : LowerCopy Z D E N :=
    ⟨KP.successor_isOrdinal (ZF.modelsKP Z) (ok.mem bk) nb,cp⟩
  have sub := ol.transitive _ lk.predecessor_mem
  exact ⟨k,jk,ctx.lim.1.mem kh,U,L,b,B,sub _ jk,low.stages ol n old,
    (fun _ ik => low.spans ol n p _ (sub _ ik)),q.1.append old.1 lk.predecessor_mem ck⟩

theoremₛ stages (ok : M.IsOrdinal κ) : Stages_d E T H := by
  refine ⟨ctx.table,?_⟩
  intro j jh a A c
  obtain ⟨_,jk,o,_,_,_,_,jl,t,_,add⟩ := ctx.later jh ok
  obtain ⟨oa,n,l⟩ := t.2 _ jl _ _ ((add.1 _ jk _ _).mp c)
  exact ⟨oa,n,UpperAppend.preserve add o jk l⟩

theoremₛ spans (ok : M.IsOrdinal κ) : Spans_d E T H := by
  intro j jh i ij x X y Y ci cj
  obtain ⟨_,jk,o,_,_,_,_,_,_,p,add⟩ := ctx.later jh ok
  exact p.before o add jk ij ci cj

end TowerUnion

end InfinitaryCombinatorics.Jensen.MorassTwo
