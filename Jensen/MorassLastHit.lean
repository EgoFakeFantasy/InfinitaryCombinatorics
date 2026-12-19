import MorassLimitHit
import MorassGreatestSource
import MorassClosedVisits

/-! # The last selected visit at or below a prescribed height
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

theoremₛ Selection.last_hit (ctx : Selection Z ω κ θ d T A D)
    (r : RawLabel_d (pairs Z) ω κ θ d h β) (sh : M.mem s h)
    (ih : M.mem i h) (le : Until_d i s) (hit : HitFrom_d (pairs Z) ω A D i h β) :
    ∃ j, M.mem j h ∧ Until_d j s ∧ HitFrom_d (pairs Z) ω A D j h β ∧
      ∀ l, M.mem l h → Until_d l s → HitFrom_d (pairs Z) ω A D l h β → Until_d l j := by
  let I := pairs Z
  have o := r.1.2.1.1
  obtainₛ Q, read := ⟪a ∈ h | Until_d(a,s) ∧ HitFrom_d(ω,A,D,a,h,β)⟫ using I
  have sub : M.MemberSubset Q h := fun _ m => ((read _).mp m).1
  have bd a (m : M.mem a Q) := ((read _).mp m).2.1
  obtain ⟨j,m,last⟩ := closed_max Z o sub ⟨i,(read _).mpr ⟨ih,le,hit⟩⟩ sh bd (by
    intro j jh jl freq
    refine (read _).mpr ⟨jh,?_,ctx.limit_hit r jh jl ?_⟩
    · rcases o.compare_eq_l Z.1 jh sh with eq|js|sj
      · exact .inl eq
      · exact .inr js
      obtain ⟨l,_,sl,n⟩ := freq _ sj
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) s (or_sub (o.mem sh) (bd _ n) _ sl)).elim
    intro z zj
    obtain ⟨a,aj,za,n⟩ := freq _ zj
    exact ⟨a,aj,za,((read _).mp n).2.2⟩)
  obtain ⟨jh,js,v⟩ := (read _).mp m
  exact ⟨j,jh,js,v,fun _ lh ls a => last _ ((read _).mpr ⟨lh,ls,a⟩)⟩

end InfinitaryCombinatorics.Jensen.Morass
