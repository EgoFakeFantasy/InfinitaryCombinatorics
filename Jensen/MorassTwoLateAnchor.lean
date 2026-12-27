import MorassTwoLateFactor

/-! # Bringing the last factor to the limit tower

For an earlier site l the successor splits its horizontal
arrow through a new level and puts gaps in the last factor.
Keep the same two arrows when passing to the limit tower, then
apply the upper action to their product.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

namespace AnchorEnd
variable (ctx : AnchorEnd Z κ θ B a r P Γ Λ F V k b g ξ q)
include ctx

theoremₛ fresh_across (sites : LateSites_d B a r P)
    (p₀ : PairAt_d P l D U i x f z p) (p₁ : PairAt_d P h E T j y u w v)
    (pred : M.SuccessorOf h l) (hh : M.mem h Γ) (step : Map_d B l h s)
    (end₁ : AnchorLeg_d a r F V j y w d) :
    FreshGaps_d F V i x z j y w d s u := by
  obtain ⟨_,run,_⟩ := ctx.run
  obtain ⟨_,anchor,fresh⟩ := sites _ _ _ _ _ _ _ _ p₁ _ _ pred step _ _ _ _ _ _ _ p₀
  have keep := (ctx.past.1 _ hh _ _ _ _ _ _ _ p₁).2.1
  have state := (run.state p₁).1
  obtain ⟨_,_,cj,wb⟩ := state.2.2.1
  obtain ⟨_,_,tower,_⟩ := state.1.1.top cj
  have cp := keep.copies tower
  have old := tower.upper ctx.ok
  have jh := tower.2.2.2.2.2.1.predecessor_mem
  have wn := old.low.down tower.2.1.predecessor_mem wb
  obtain ⟨_,_,_,final,_⟩ := ctx.top.1.1
  have up := final.upper ctx.ot
  have jk := (ctx.past.1 _ hh _ _ _ _ _ _ _ p₁).1
  have inFinal := up.ord.transitive _ final.2.2.2.2.2.1.predecessor_mem _ jk
  obtain rfl := (anchor.copy old jh wn cp.1 cp.2).unique up inFinal end₁
  exact fresh.copy old jh wn cp.1 cp.2

theoremₛ late_after (base : Base Z ω θ) (sites : LateSites_d B a r P)
    (p₀ : PairAt_d P l D U i x f z p) (p₁ : PairAt_d P h E T j y u w v)
    (pred : M.SuccessorOf h l) (hh : M.mem h Γ)
    (before : BeforeRails_d V k ξ o c) (oi : M.mem o i)
    (t₀ : Map_d B l Γ t) (leg : AnchorLeg_d a r F V k b ξ n) :
    LateFactor_d F b ξ n g t c := by
  have hΛ := ctx.plan.1.transitive _ ctx.last _ hh
  obtain ⟨_,s₀⟩ := ctx.plan.leg hΛ pred.predecessor_mem
  obtain ⟨_,s₁⟩ := ctx.plan.leg ctx.last hh
  obtain ⟨_,_,cl⟩ := ctx.plan.rows.cell (ctx.plan.1.transitive _ ctx.last _ t₀.1)
  obtain ⟨_,_,ch⟩ := ctx.plan.rows.cell hΛ
  obtain ⟨_,_,ck⟩ := ctx.plan.rows.cell ctx.last
  obtain ⟨_,old,_,_,carry⟩ := ctx.compare p₁ s₁ leg
  obtain ⟨_,row,arc⟩ := ctx.read p₁ s₁
  obtain ⟨_,_,_,tower,_⟩ := ctx.top.1.1
  have up := tower.upper ctx.ot
  have kh := tower.2.2.2.2.2.1.predecessor_mem
  exact (ctx.fresh_across sites p₀ p₁ pred hh s₀ old).late up kh
    (ctx.top.1.1.branch_action base) before oi (arc.square up kh) carry
    (row _ _ ch) (ctx.top.1.2.2.2 _ _ ck)
    (ctx.plan.arrow hΛ cl ch s₀) (ctx.plan.arrow ctx.last ch ck s₁)
    (ctx.plan.arrow ctx.last cl ck t₀) (ctx.plan.product ctx.last s₀ s₁ t₀)

end AnchorEnd

end InfinitaryCombinatorics.Jensen.MorassTwo
