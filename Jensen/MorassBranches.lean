import MorassLowerPoint

/-! # Factoring all lower points at once

Each earlier label uses the restriction of the same chart. This
is essential when several comparisons meet at different points
of a common initial segment.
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

theoremₛ LowerPoint_d.factor (big : LowerPoint_d (pairs Z) ω A κ α X i)
    (win : SpanChart Z ω T A κ β U L X P S j i δ)
    (sm : SmallLimit_d (pairs Z) ω κ α) (e : Rd_entry_d α γ j)
    (ik : M.mem i κ) (il : M.IsLimitOrdinal i)
    (ai : M.MemberSubset a i) (cp : Copies_d j H Q) :
    LowerPoint_d (pairs Z) ω A κ α H a ↔ LowerPoint_d (pairs Z) ω A i γ Q a := by
  obtain ⟨V,N,D,R,F,t,p,Y,l,std,vx,cut,cmp⟩ := big
  have c := win.chart
  have arc := win.arc
  obtain ⟨G,f⟩ := c.map vx
  obtain ⟨G',L',B',W',E',s',m,k,ξ,l',std',tr,_,_,cc,_⟩ :=
    cmp.condense arc.hierarchy l std sm.2.1 sm.1 ik il
  obtain ⟨eq,eq',map⟩ := image_of_restriction Z c.iso c.vt cut
    (arc.good l.1).tr l.2.1 e f cc.sy.iso cc.tv tr
  subst G' ξ
  obtain ⟨H',h⟩ := slice_ex Z H V
  obtain ⟨Q',q⟩ := slice_ex Z Q G
  have sub := copies_of_restriction c.iso f cut map cp h q
  have ku := sub_comp (sm.2.1.transitive _ sm.1) l.2.1
  exact (lower_point_iff arc.hierarchy l std h).trans
    ((and_congr (cp.at_edge c.iso f) (cmp.factor cc ku tr ai sub)).trans
      (lower_point_iff arc.hierarchy l' std' q).symm)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Branches_d / branchesMorass_m (ω A κ β X i) in M using I :=
  ⟪Horizon_d(ω,κ,β,X) ∧ LowerFamily_d(ω,A,κ,β,X,i) ∧
    ∀ α ∈ β, α ∈ X → SmallLimit_d(ω,κ,α) → LowerPoint_d(ω,A,κ,α,X,i)⟫

theoremₛ Branches_d.factor (big : Branches_d (pairs Z) ω A κ β X i)
    (win : SpanChart Z ω T A κ β U L X P S j i δ)
    (ik : M.mem i κ) (il : M.IsLimitOrdinal i)
    (ai : M.MemberSubset a i) (cp : Copies_d j H Q) :
    Branches_d (pairs Z) ω A κ β H a ↔ Branches_d (pairs Z) ω A i δ Q a := by
  refine and_congr (big.1.factor win cp) (and_congr (big.2.1.factor win cp ai) ?_)
  constructor
  · intro h γ gd gq sm
    obtain ⟨α,ah,e⟩ := cp.2 _ gq
    have ab := (win.tr.2 _ _ e).mpr gd
    have s := (win.label big.1 ab e).mpr sm
    exact ((big.2.2 _ ab (win.chart.src e) s).factor win s e ik il ai cp).mp
      (h _ ab ah s)
  intro h α ab ah sm
  obtain ⟨γ,gq,e⟩ := cp.1 _ ah
  exact ((big.2.2 _ ab (win.chart.src e) sm).factor win sm e ik il ai cp).mpr
    (h _ ((win.tr.2 _ _ e).mp ab) gq ((win.label big.1 ab e).mp sm))

end InfinitaryCombinatorics.Jensen.Morass
