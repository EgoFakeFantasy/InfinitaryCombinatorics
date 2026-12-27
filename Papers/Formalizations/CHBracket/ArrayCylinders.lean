import Formalizations.CHBracket.ArraySeparation

/-!
# The color of an open rectangle

A pair of histories at the same depth decides a color when the
first-coordinate bits differ. Every extension of either history
retains that cell of the square.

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

set_predicate Decision_d / arrayDecision_m (α H K T n x y a) in S :=
  ⟪arrayDiffer_sat_l(K,α,x,y) ∧ ∃ p q, arrayNode_sat_l(T,n,x,p) ∧
    arrayNode_sat_l(T,n,y,q) ∧ arrayPaint_sat_l(H,p,q,a)⟫

set_predicate Color_d / arrayColor_m (α H K T x y a) in S :=
  ⟪∃ n u v, historyTrunc_sat_l(n,x,u) ∧ historyTrunc_sat_l(n,y,v) ∧
    Decision_d(α,H,K,T,n,u,v,a)⟫

theorem diff_up (t : Trunc_d (S := S) n x u) (l : Trunc_d (S := S) n y v)
    (e : Differ_d (S := S) K i u v) : Differ_d (S := S) K i x y := by
  obtain ⟨r,k,d⟩ := e
  have rn := diff_pos (trunc_sub t) (trunc_sub l) d
  exact ⟨r,k,fun h => d ((trunc_on t rn).trans (h.trans (trunc_on l rn).symm))⟩

theorem color_diff (e : Color_d (S := S) α H K T x y a) : Differ_d (S := S) K α x y := by
  obtain ⟨_,_,_,t,l,u,_⟩ := e
  exact diff_up t l u

theorem palette (part : Partition_d (S := S) d B V H)
    (e : Color_d (S := S) α H K T x y a) : S.mem a d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := e
  exact hue part h

namespace ReadingTree
variable (v₀ : ReadingTree τ g₀ H p K T)
include v₀

theorem colored (e : Differ_d (S := S) K τ.α x y) :
    ∃ a, Color_d (S := S) τ.α H K T x y a := by
  obtain ⟨r,k,d⟩ := e
  obtain ⟨n,sc,hn⟩ := v₀.omega.1.2 _ (coords π.z v₀.schedule.1 k).1
  obtain ⟨u,t⟩ := truncate π.z n x
  obtain ⟨v,l⟩ := truncate π.z n y
  obtain ⟨q,hq⟩ := v₀.node hn (trunc_sub t)
  obtain ⟨s,hs⟩ := v₀.node hn (trunc_sub l)
  have f : Differ_d (S := S) K τ.α u v := ⟨r,k,fun h =>
    d ((trunc_on t sc.predecessor_mem).symm.trans (h.trans (trunc_on l sc.predecessor_mem)))⟩
  obtain ⟨a,h⟩ := v₀.reads hq hs f
  exact ⟨a,n,u,v,t,l,f,q,s,hq,hs,h⟩

theorem subrectangle (sq : Square (S := S) τ.Q π.R B V) (part : Partition_d (S := S) d B V H)
    (e : Decision_d (S := S) τ.α H K T n x y a)
    (b : Node_d (S := S) T m u q) (c : Node_d (S := S) T l v r)
    (nm : n = m ∨ S.mem n m) (nl : n = l ∨ S.mem n l)
    (t : Trunc_d (S := S) n u x) (f : Trunc_d (S := S) n v y) :
    Paint_d (S := S) H q r a := by
  obtain ⟨_,_,_,h,k,w'⟩ := e
  exact downward π.z sq part w' (v₀.point b).2.2 (v₀.point c).2.2
    (v₀.lower h b nm t) (v₀.lower k c nl f)

theorem decision_depth (e : Decision_d (S := S) τ.α H K T n x y a) : S.mem n w := by
  obtain ⟨_,_,_,h,_⟩ := e
  exact (v₀.point h).1

theorem coherent (sq : Square (S := S) τ.Q π.R B V) (part : Partition_d (S := S) d B V H)
    (u : Color_d (S := S) τ.α H K T x y a) (v : Color_d (S := S) τ.α H K T x y b) :
    a = b := by
  obtain ⟨n,x',y',s,t,d'⟩ := u
  obtain ⟨m,u',v',c,f,e⟩ := v
  have hn := v₀.decision_depth d'
  have hm := v₀.decision_depth e
  obtain ⟨l,hl,nl,ml,_⟩ := later_three π.z v₀.omega hn hm hm
  obtain ⟨z,k⟩ := truncate π.z l x
  obtain ⟨o,i⟩ := truncate π.z l y
  obtain ⟨q,hq⟩ := v₀.node hl (trunc_sub k)
  obtain ⟨r,hr⟩ := v₀.node hl (trunc_sub i)
  have sub {j} (h : S.mem j l) := (v₀.ordinal.mem hl).transitive.memberSubset h
  exact single π.z part
    (v₀.subrectangle sq part d' hq hr (.inr nl) (.inr nl)
      (trunc_between (sub nl) k s) (trunc_between (sub nl) i t))
    (v₀.subrectangle sq part e hq hr (.inr ml) (.inr ml)
      (trunc_between (sub ml) k c) (trunc_between (sub ml) i f))

end ReadingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
