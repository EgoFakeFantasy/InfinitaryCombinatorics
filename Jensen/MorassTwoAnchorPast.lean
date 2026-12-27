import MorassTwoAnchorMarks

/-! # Old marked maps in a common upper row

The width bound at the new row may be larger than the old bound.
This lets internal limit rows and the final row use the same argument.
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

structure AnchorEnd (Z : M.Models ZF) (κ θ B a r P Γ Λ F V j y g w q : M.Domain) : Prop where
  ok : M.IsOrdinal κ
  ot : M.IsOrdinal θ
  plan : OrdinalPlan_d θ Λ B
  run : ∃ Ω, PairRun Z κ B B P Ω ∧ M.MemberSubset Γ Ω
  old : AnchorSites_d B a r P
  last : M.mem Γ Λ
  top : PairState_d (pairs Z) θ B B Γ F V j y g w q
  past : PairPast_d B B P Γ F V j y g w q

namespace AnchorEnd
variable (ctx : AnchorEnd Z κ θ B a r P Γ Λ F V j y g w q)
include ctx

theoremₛ read (p₀ : PairAt_d P h D U i x f z p) (s₀ : Map_d B h Γ s) :
    AnchorState_d B a r h F V i x f z p ∧
      (∀ σ A, Cell_d B h σ A → RowMark_d F x σ f) ∧
      TwinArc_d F V i j x y z w f g p q s s := by
  obtain ⟨_,run,_⟩ := ctx.run
  have state := (run.state p₀).1
  have step := ctx.past.1 _ s₀.1 _ _ _ _ _ _ _ p₀
  refine ⟨(ctx.old _ _ _ _ _ _ _ _ p₀).copy ctx.ok state step.2.1,?_,
    step.2.2.2.2 _ _ s₀ s₀⟩
  intro _ _ c
  obtain ⟨_,_,ci,xb⟩ := state.1.2.2.1
  obtain ⟨_,_,tower,_⟩ := state.1.1.top ci
  exact (state.1.2.2.2 _ _ c).copy (step.2.1.copies tower).1
    ((tower.upper ctx.ok).low.down tower.2.1.predecessor_mem xb)

theoremₛ leg (ne : ∃ l, M.mem l Γ) : ∃ e, AnchorLeg_d a r F V j y w e := by
  obtain ⟨l,lg⟩ := ne
  obtain ⟨_,run,sub⟩ := ctx.run
  obtain ⟨_,_,_,_,_,_,_,v,_⟩ := run.atPair l (sub _ lg)
  obtain ⟨_,s⟩ := ctx.plan.leg ctx.last lg
  obtain ⟨⟨_,old,_⟩,_,link⟩ := ctx.read v s
  obtain ⟨_,rail⟩ := link.link.rail
  obtain ⟨_,_,_,tower,_⟩ := ctx.top.1.1
  have up := tower.upper ctx.ot
  have jh := tower.2.2.2.2.2.1.predecessor_mem
  obtain ⟨_,move⟩ := rail.carry up jh old.1
  exact ⟨_,old.advance up jh move⟩

theoremₛ compare (p₀ : PairAt_d P h D U i x f z p) (s₀ : Map_d B h Γ s)
    (last : AnchorLeg_d a r F V j y w d) :
    ∃ e, AnchorLeg_d a r F V i x z e ∧ Product_d f e p ∧ DelayedGaps_d B h f e ∧
      Rung_d F V i x z e j y w d := by
  obtain ⟨⟨_,old,mul,gaps⟩,_,link⟩ := ctx.read p₀ s₀
  obtain ⟨_,rail⟩ := link.link.rail
  obtain ⟨_,_,_,tower,_⟩ := ctx.top.1.1
  exact ⟨_,old,mul,gaps,old.carry (tower.upper ctx.ot)
    tower.2.2.2.2.2.1.predecessor_mem rail last⟩

end AnchorEnd

end InfinitaryCombinatorics.Jensen.MorassTwo
