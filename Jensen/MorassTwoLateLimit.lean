import MorassTwoLateAnchor

/-! # Recurrent gaps for every earlier block of marks

The witnessing physical level can be required to exceed any strict
predecessor of the terminal right coordinate. The quantifiers work
also at intermediate limits of countable cofinality.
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

set_predicate RecurringLeg_d / morassTwoRecurringLeg_m (B Γ F b ξ n g) in M :=
  ⟪∀ l t, Map_d(B,l,Γ,t) → ∀ c ∈ ξ, LateFactor_d(F,b,ξ,n,g,t,c)⟫

namespace AnchorEnd
variable (ctx : AnchorEnd Z κ θ B a r P Γ Λ F V k b g ξ q)
include ctx

theoremₛ clock_limit (lim : M.IsLimitOrdinal Γ) : M.IsLimitOrdinal k := by
  obtain ⟨_,run,sub⟩ := ctx.run
  obtain ⟨_,m⟩ := lim.2.1
  obtain ⟨_,_,_,_,_,_,_,site,_⟩ := run.atPair _ (sub _ m)
  obtain ⟨_,_,_,top,_⟩ := ctx.top.1.1
  refine ⟨(top.upper ctx.ot).ord.mem top.2.2.2.2.2.1.predecessor_mem,
    ⟨_,(ctx.past.1 _ m _ _ _ _ _ _ _ site).1⟩,?_⟩
  intro o ok
  obtain ⟨_,l,_,_,_,_,_,_,_,p₀,v⟩ := ctx.past.2 lim _ ok
  exact ⟨_,(ctx.past.1 _ l _ _ _ _ _ _ _ p₀).1,v⟩

theoremₛ recurrence (base : Base Z ω θ) (lim : M.IsLimitOrdinal Γ)
    (sites : LateSites_d B a r P) (leg : AnchorLeg_d a r F V k b ξ n) :
    RecurringLeg_d B Γ F b ξ n g := by
  intro l t t₀ c cξ
  obtain ⟨_,_,_,tower,_⟩ := ctx.top.1.1
  have up := tower.upper ctx.ot
  have kh := tower.2.2.2.2.2.1.predecessor_mem
  obtain ⟨_,ok,before⟩ := up.before_rails kh (ctx.clock_limit lim) ctx.top.2.2.1 cξ
  obtain ⟨_,mg,_,_,_,_,_,_,_,at₀,oi⟩ := ctx.past.2 lim _ ok
  obtain ⟨u,ug,mu,lu⟩ := higher Z lim mg t₀.1
  obtain ⟨_,run,sub⟩ := ctx.run
  obtain ⟨_,_,_,_,_,_,_,at₁,_⟩ := run.atPair _ (sub _ ug)
  have jk := (ctx.past.1 _ ug _ _ _ _ _ _ _ at₁).1
  obtain ⟨h,_,pred⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (lim.1.mem ug)
  have hg := below_limit Z lim ug pred
  obtain ⟨_,_,_,_,_,_,_,at₂,_⟩ := run.atPair _ (sub _ hg)
  obtain ⟨_,s⟩ := ctx.plan.leg ctx.last ug
  have late := ctx.late_after base sites at₁ at₂ pred hg before
    ((ctx.clock_limit lim).1.mem jk |>.transitive _ (run.link at₀ at₁ mu).1 _ oi) s leg
  have uΛ := ctx.plan.1.transitive _ ctx.last _ ug
  obtain ⟨_,m⟩ := ctx.plan.leg uΛ lu
  obtain ⟨_,_,cl⟩ := ctx.plan.rows.cell (ctx.plan.1.transitive _ ctx.last _ t₀.1)
  obtain ⟨_,_,cu⟩ := ctx.plan.rows.cell uΛ
  obtain ⟨_,_,ck⟩ := ctx.plan.rows.cell ctx.last
  apply late.restrict
  intro i j ij
  obtain ⟨_,_,e⟩ := (ctx.plan.product ctx.last m s t₀).middle
    (ctx.plan.arrow uΛ cl cu m).fn (ctx.plan.arrow ctx.last cu ck s).fn
    (ctx.plan.arrow ctx.last cl ck t₀).fn ij
  exact ⟨_,e⟩

end AnchorEnd

end InfinitaryCombinatorics.Jensen.MorassTwo
