import Formalizations.CHBracket.ArrayGrades
import Formalizations.CHBracket.ArrayAggregation

/-!
# Propagating protection backwards through the earlier levels

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

namespace SplittingTree
variable (v₀ : SplittingTree τ g₀ K T)
include v₀

theorem merge_children (comb : π.Combines) (hl : S.mem l w)
    (hm : S.mem m w) (ml : m = l ∨ S.mem m l) (sc : S.SuccessorOf m n) (e : Rd_entry_d n i K)
    (t : Trunc_d (S := S) n y x) (sy : S.MemberSubset y m) (ny : S.mem n y)
    (a : Merge π T l n x p) :
    ∃ q r, Merge π T l m x q ∧ Merge π T l m y r ∧ g₀.Fork i p q r ∧ π.Join q r p := by
  have sx : S.MemberSubset x m := fun _ h => succ_sub sc _ (trunc_sub t _ h)
  obtain ⟨q,hq⟩ := v₀.merge comb hl ml sx
  obtain ⟨r,hr⟩ := v₀.merge comb hl ml sy
  exact ⟨q,r,hq,hr,v₀.fork_of_merge comb hl hm ml sc e t sy ny a hq hr⟩

theorem lift_protection (comb : π.Combines) (hl : S.mem l w) (hv : S.mem v w)
    (lv : l = v ∨ S.mem l v) (nl : S.mem n l) (hj : S.mem j w)
    (sc : S.SuccessorOf j n) (e : Rd_entry_d n k K) (h : Protected g₀ T i m l v j)
    (inc : ∀ p q r s t u, g₀.Fork k p q r → g₀.Fork k s t u → π.Join t u s →
      π.Le s p → π.Le t q → π.Le u r → g₀.KeepsAt i m q t → g₀.KeepsAt i m r u →
      g₀.KeepsAt i m' p s) : Protected g₀ T i m' l v n := by
  intro x sx p s a b
  have jl := v₀.after hl nl hj sc
  have nv : S.mem n v := by
    rcases lv with rfl|z
    · exact nl
    exact (v₀.ordinal.mem hv).transitive _ z _ nl
  obtain ⟨y,sy,c,ny⟩ := add_bit π.z sc sx
  obtain ⟨q,r,xq,yr,f,_⟩ := v₀.merge_children comb hl hj jl sc e c sy ny a
  obtain ⟨t,u,xt,yu,g,d⟩ := v₀.merge_children comb hv hj (v₀.after hv nv hj sc) sc e c sy ny b
  exact inc _ _ _ _ _ _ f g d (v₀.deeper a b hl (.inr nl) lv)
    (v₀.deeper xq xt hl jl lv) (v₀.deeper yr yu hl jl lv)
    (h x (fun _ b' => succ_sub sc _ (sx _ b')) _ _ xq xt) (h y sy _ _ yr yu)

theorem propagate (comb : π.Combines) (ei : g₀.Active i) (hm : S.mem m w)
    (hl : S.mem l w) (hv : S.mem v w) (lv : l = v ∨ S.mem l v)
    (hj : S.mem j w) (jl : j = l ∨ S.mem j l) (h : Protected g₀ T i m l v j)
    (nj : n = j ∨ S.mem n j) : Protected g₀ T i m l v n := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let N := g₀.N
  obtainₛ X,c := ⟪r ∈ j | ¬ arrayProtected_sat_l(k,B,R,L,N,T,i,m,l,v,r)⟫
  refine backward π.z v₀.omega hj (Protected g₀ T i m l v) ⟨_,c⟩ h ?_ nj
  intro r s rj hs sc h'
  obtain ⟨a,ea,e⟩ := v₀.schedule.1.2.1 r (v₀.ordinal.transitive _ hj _ rj)
  have rl := v₀.sub hl jl _ rj
  exact v₀.lift_protection comb hl hv lv rl hs sc e h'
    fun _ _ _ _ _ _ => same_grade v₀.omega comb ei ea hm

end SplittingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
