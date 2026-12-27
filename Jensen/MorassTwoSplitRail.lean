import MorassTwoMarkedTurn

/-! # A factor strictly past every old lower level

After the first move, the old right coordinate has image r.
The second move acts at r. All levels strictly below the old
right coordinate remain below r in the composite.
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

set_predicate SplitRail_d / morassTwoSplitRail_m (U i x z k y w r) in M :=
  ⟪∃ n, Rail_d(U,i,x,z,k,y,w,n) ∧
    ∀ a ∈ z, ∀ b, Level_d(n,a,b) → b ∈ r⟫

set_predicate TailFactor_d / morassTwoTailFactor_m (D y w d r f g) in M :=
  ⟪Leg_d(D,y,r,f) ∧ Leg_d(D,r,w,g) ∧ Product_d(f,g,d)⟫

set_predicate FreshGaps_d / morassTwoFreshGaps_m (D U i x z k y w d s h) in M :=
  ⟪∃ r f g, SplitRail_d(U,i,x,z,k,y,w,r) ∧ TailFactor_d(D,y,w,d,r,f,g) ∧
    ∀ a b u v, rd_entry0_sat_l(a,b,s) → rd_entry0_sat_l(b,u,h) →
      rd_entry0_sat_l(u,v,f) → ArrowGap_d(g,v)⟫

theoremₛ Rail_d.before_split (old : Rail_d U i x z j y r m)
    (step : SingleWitness_d D U j k r w n g) (ctx : UpperDiagram Z D N U H)
    (kh : M.mem k H) : SplitRail_d U i x z k y w r := by
  obtain ⟨_,_,_,_,_,cj,ck,levels,shift⟩ := step.2.2.2
  obtain ⟨_,_,ci,za⟩ := old.2.2.1
  have jh := ctx.ord.transitive _ kh _ step.1.1
  have ih := ctx.ord.transitive _ jh _ old.1.1
  have oa := ctx.stages.ord ih ci
  obtain ⟨_,_,yr⟩ := old.bounds ctx jh ci cj
  obtain ⟨l,leg,p⟩ := ((ctx.stages.row kh ck).triple old.1.1 step.1.1 ci).1 _ _ old.1 step.1
  have em := (ctx.stages.row jh cj).map ci old.1
  have final := (ctx.stages.row kh ck).map ci leg
  refine ⟨l,⟨leg,old.2.1,old.2.2.1,
    p.1 _ _ _ (.inr (oa.transitive _ za _ old.2.1)) old.2.2.2.1 (levels.level (shift.1 _ yr)),
    p.1 _ _ _ (.inr za) old.2.2.2.2 (levels.level shift.2.1)⟩,?_⟩
  intro a az b ab
  have aa : Le_d a _ := .inr (oa.transitive _ za _ az)
  obtain ⟨c,_,ac,_⟩ := em.fn.level aa
  have cr := em.2.1.2.1 _ _ _ _ az (.inr za) ac old.2.2.2.2
  exact final.level_eq aa (p.1 _ _ _ aa ac (levels.level (shift.1 _ cr))) ab ▸ cr

theoremₛ FreshGaps_d.copy (p₀ : FreshGaps_d D U i x z k y w d s h)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H) (wn : M.mem w N)
    (low : Copies_d N D F) (up : Copies_d H U V) : FreshGaps_d F V i x z k y w d s h := by
  obtain ⟨r,f,g,⟨n,⟨l,a,⟨_,_,c,b⟩,e⟩,bound⟩,⟨u,v,p⟩,cuts⟩ := p₀
  have ih := ctx.ord.transitive _ kh _ l.1
  exact ⟨r,f,g,⟨n,⟨up.leg kh l,a,⟨_,_,(up _ ih _ _).mpr c,b⟩,e⟩,bound⟩,
    ⟨low.leg (ctx.low.down wn v.1) u,low.leg wn v,p⟩,cuts⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
