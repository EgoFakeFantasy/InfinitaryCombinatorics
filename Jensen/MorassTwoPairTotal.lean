import MorassTwoPairTable

/-! # Small and full length paired runs

At length κ, use the clock bound to obtain both cofinalities.
For shorter sequences take a proper extension of the first
schedule and recover the entire original record there.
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

theoremₛ PairSchedule.full (ctx : PairSchedule Z κ B C P κ R S X Y)
    (base : Base Z ω κ) (one : OrdinalPlan_d κ κ B) (two : OrdinalPlan_d κ κ C) :
    ∃ E T, PairTable_d (pairs Z) κ κ B C P E T := by
  obtain ⟨H,clock,_⟩ := ctx.firstRun.clock base.ord base.lim
  have h := clock.full rfl
  subst H
  obtain ⟨E,T,proper,all⟩ := clock.finish
  have union : PairUnion Z κ B C P κ R S X Y κ E κ T := ⟨ctx,all⟩
  obtain ⟨J,L,W,idx⟩ := union.index
  refine ⟨E,T,proper,ctx.record base.ord (fun _ _ _ _ _ _ _ _ => union.keeps),?_⟩
  intro _
  refine ⟨all.root,all.moves,J,L,W,idx.shift one two (fun _ h => h),?_⟩
  intro i x z
  constructor
  · rintro ⟨ix,iz⟩
    obtain ⟨_,_,_,_,_,_,a⟩ := idx.read ix
    obtain rfl := idx.second.arrow.eq iz (idx.hit a).2
    exact ⟨_,_,_,_,_,a⟩
  rintro ⟨_,_,_,_,_,a⟩
  exact idx.hit a

theoremₛ PairRun.tables (ctx : PairRun Z κ B C P Γ)
    (base : Base Z ω κ) (one : OrdinalPlan_d κ Γ B) (two : OrdinalPlan_d κ Γ C) :
    ∃ E T, PairTable_d (pairs Z) κ Γ B C P E T := by
  obtain ⟨_,_,_,_,r⟩ := ctx.schedule one two (fun _ h => h)
  rcases Le_d.of_sub Z ctx.seq.1 base.ord one.2.1 with rfl|gk
  · exact r.full base one two
  obtain ⟨E,T,proper,keep⟩ := r.firstRun.through base gk
  refine ⟨E,T,proper,ctx.record base.ord ?_,?_⟩
  · intro _ _ _ _ _ _ _ _ s
    exact keep _ _ _ _ _ _ (r.lower s)
  rintro rfl
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ gk).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
