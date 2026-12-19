import MorassCrossingSupply

/-! # Enlarging the seed on the reached cut

Both endpoint arguments use the same family of approximations.
For the discontinuous endpoint the enlarged seed is κ. For a
continuous endpoint the cut is the entire covering schedule.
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

structure Enlargement (Z : M.Models ZF)
    (ω T A κ β U L B W E s p i X r a Y : M.Domain) : Prop where
  arc : Archive Z ω T A
  sm : SmallLimit_d (pairs Z) ω κ β
  wk : M.mem ω κ
  kl : M.IsLimitOrdinal κ
  loc : FirstSpan_d (pairs Z) ω A κ β U L B W E s
  std : Standard_d (pairs Z) ω U L B s κ p
  visit : Crossing_d (pairs Z) ω A κ β i X
  ik : M.mem i κ
  reach : Reach_d W s X r
  op : OpenCut W r
  ia : M.MemberSubset i a
  ak : M.MemberSubset a κ
  hull : Hull_d U B r a p p Y

theoremₛ SpanComparison_d.open_reach
    (h : SpanComparison_d (pairs Z) ω κ β U B W s p i X)
    (arc : Archive Z ω T A) (l : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (std : Standard_d (pairs Z) ω U L B s κ p) (sm : SmallLimit_d (pairs Z) ω κ β)
    (ik : M.mem i κ) (il : M.IsLimitOrdinal i) (reach : Reach_d W s X r) :
    OpenCut W r := by
  obtain ⟨_,_,_,_,_,_,_,_,_,v,_,_,_,_,cc,_⟩ :=
    h.condense arc.hierarchy l std sm.2.1 sm.1 ik il
  obtain ⟨e,es,a⟩ := h.2.2.2.1
  have sy := cc.sy
  refine ⟨⟨e,reach.hit es a⟩,?_⟩
  intro b br
  obtain ⟨bs,f,fs,on',bf⟩ := (reach b).mp br
  obtain ⟨x,xt,fx⟩ := sy.push _ fs on'
  obtain ⟨y,yt,xy⟩ := v.no_last arc.hierarchy xt
  obtain ⟨g,gs,gy⟩ := sy.pull _ yt
  have fg := (sy.cmp fs gs xt yt fx gy).mpr xy
  exact ⟨g,reach.hit gs (gy.left sy.iso),bf.elim (fun eq => eq.symm ▸ fg)
    (fun lt => sy.src.trans bs fs gs lt fg)⟩

namespace Enlargement
variable (big : Enlargement Z ω T A κ β U L B W E s p i X r a Y)
include big

theoremₛ src : Basis Z ω U B W s :=
  (big.arc.good big.loc.1).toBasis.cut big.loc.2.2.2.1.1

theoremₛ cmp : SpanComparison_d (pairs Z) ω κ β U B W s p i X :=
  ((crossing_iff big.arc.hierarchy big.loc big.std).mp big.visit).2

theoremₛ seg : Seg_d W s r := big.reach.seg big.src.ord

theoremₛ sub : M.MemberSubset X Y :=
  (big.reach.hull Z big.src.ord big.cmp.1).seed_mono big.hull big.ia

theoremₛ kx : M.mem κ X := big.cmp.2.1

theoremₛ ky : M.mem κ Y := big.sub _ big.kx

theoremₛ small : SpanComparison_d (pairs Z) ω κ β U B W r p i X := by
  obtain ⟨e,es,on'⟩ := big.cmp.2.2.2.1
  have k := big.reach.hull Z big.src.ord big.cmp.1
  exact ⟨k,big.kx,k.fix_iff.mpr (big.cmp.1.fix_iff.mp big.cmp.2.2.1),
    ⟨e,big.reach.hit es on',on'⟩,big.cmp.2.2.2.2.restrict big.seg⟩

end Enlargement

end InfinitaryCombinatorics.Jensen.Morass
