import MorassTwoPairCompose
import MorassTwoTwinBridge

/-! # A two-split successor satisfies all earlier comparisons

Use the actual window on the last interval. For a strictly
earlier site the two comparison maps are determined by composition,
with no extra demand for another successor split.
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

/-- The same physical window may carry a different upper mark if its
pullback and the prescribed comparison have already been verified. -/
theoremₛ TwinBridge_d.next_mark (step :
    TwinBridge_d (pairs Z) κ D U i a x z f p β τ s u F W k y w g v)
    (ok : M.IsOrdinal κ) (one : OrdinalPlan_d κ Γ B) (two : OrdinalPlan_d κ Γ C)
    (hg : M.mem h Γ) (ctx : PairRun Z κ B C P h) (hl : M.SuccessorOf h l)
    (old : PairAt_d P l D U i x f z p) (ci : Cell_d U i a A)
    (ch : Cell_d B h β G) (dh : Cell_d C h γ Y)
    (m : Map_d B l h s) (n : Map_d C l h t)
    (win : TwinWindow_d F W i k x y z w f p)
    (mk' : RowMark_d F w γ q) (arc : TwinArc_d F W i k x y z w f g p q s t) :
    PairRule_d (pairs Z) κ B C b P h F W k y g w q := by
  obtain ⟨ik,ay,yw,top,keep,⟨_,_,ck,wc⟩,reset,mk,_,_⟩ := step
  have mid := (ctx.state old).1
  have lh := hl.predecessor_mem
  have root := keep.1.rooted mid.1.2.1 Z ok (mid.1.1.small ok) ok
  obtain ⟨_,_,dst,_⟩ := top.top ck
  have up := dst.upper ok
  have kh := dst.2.2.2.2.2.1.predecessor_mem
  have yc := (up.stages.ord kh ck).transitive _ wc _ yw
  have last : PairState_d (pairs Z) κ B C h F W k y g w q :=
    ⟨⟨top,root,⟨_,_,ck,yc⟩,fun _ _ c => (one.rows.eq hg ch c).1 ▸ mk⟩,
      yw,⟨_,_,ck,wc⟩,fun _ _ c => (two.rows.eq hg dh c).1 ▸ mk'⟩
  have link : PairLink_d B C l D U i x f z p h F W k y g w q := by
    obtain ⟨_,_,src,_⟩ := mid.1.1.top ci
    obtain ⟨_,_,_,_,_,hj,st,_⟩ := src
    refine ⟨ik,keep,fun _ _ c => (st.1.eq hj.predecessor_mem ci c).1 ▸ ay,
      fun _ => ⟨reset,win⟩,?_⟩
    intro _ _ e d
    obtain rfl := one.unique hg m e
    obtain rfl := two.unique hg n d
    exact arc
  refine ⟨last,⟨?_,?_⟩,fun empty => (empty _ lh).elim⟩
  · intro r rh E V j u d v e a₀
    rcases pred_cases Z hl rh with rfl|rl
    · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := old.eq a₀ ctx.seq
      exact link
    exact (ctx.link a₀ old rl).compose link ok one two hg rl lh mid last
  intro lim
  exact (Fine.no_succ Z lim hl).elim

theoremₛ TwinBridge_d.next_pair (step :
    TwinBridge_d (pairs Z) κ D U i a x z f p β γ s t F W k y w g q)
    (ok : M.IsOrdinal κ) (one : OrdinalPlan_d κ Γ B) (two : OrdinalPlan_d κ Γ C)
    (hg : M.mem h Γ) (ctx : PairRun Z κ B C P h) (hl : M.SuccessorOf h l)
    (old : PairAt_d P l D U i x f z p) (ci : Cell_d U i a A)
    (ch : Cell_d B h β G) (dh : Cell_d C h γ Y)
    (m : Map_d B l h s) (n : Map_d C l h t)
    (win : TwinWindow_d F W i k x y z w f p) :
    PairRule_d (pairs Z) κ B C b P h F W k y g w q := by
  obtain ⟨_,_,_,dst,_⟩ := step.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,mk,change⟩ := id step
  exact step.next_mark ok one two hg ctx hl old ci ch dh m n win mk
    (change.arc (dst.upper ok) dst.2.2.2.2.2.1.predecessor_mem)

end InfinitaryCombinatorics.Jensen.MorassTwo
