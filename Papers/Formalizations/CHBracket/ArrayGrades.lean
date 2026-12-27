import Formalizations.CHBracket.ArrayAggregation

/-!
# Grades across a pair of successive finite joins

Rejoining the protected children at the scheduled coordinate
protects one additional level there. Other coordinates retain
the grade already obtained on both children.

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

set_predicate Protected_d / arrayProtected_m (k B R L N T i m l u n) in S :=
  ⟪∀ x, x ⊆ n → ∀ p q, arrayMerge_sat_l(B,R,T,l,n,x,p) →
    arrayMerge_sat_l(B,R,T,u,n,x,q) → keepsAt_sat_l(k,B,R,L,N,i,m,p,q)⟫

abbrev Protected (g₀ : Grades π w) (T i m l u n) :=
  Protected_d (S := S) π.k π.B π.R π.L g₀.N T i m l u n

theorem raise_grade (hw : S.IsOmega w) (comb : π.Combines) (ei : g₀.Active i)
    (hm : S.mem m w) (hn : S.mem n w) (sc : S.SuccessorOf n m)
    (d : g₀.Fork i p q r) (e : g₀.Fork i s t u) (j : π.Join t u s)
    (tq : π.Le t q) (ur : π.Le u r)
    (a : g₀.KeepsAt i m q t) (b : g₀.KeepsAt i m r u) : g₀.KeepsAt i n p s := by
  obtain ⟨ht,hu,_,_,_,f,g⟩ := g₀.fork_spec ei e
  obtain ⟨s',h,_,_,k,v⟩ := g₀.fork_up hw comb ei hm hn sc d ht hu tq ur f g a b
  exact π.join_unique h.1 e.1 v j ▸ k

theorem same_grade (hw : S.IsOmega w) (comb : π.Combines) (ei : g₀.Active i)
    (ek : g₀.Active k) (hm : S.mem m w)
    (d : g₀.Fork k p q r) (e : g₀.Fork k s t u) (j : π.Join t u s)
    (sp : π.Le s p) (tq : π.Le t q) (ur : π.Le u r)
    (a : g₀.KeepsAt i m q t) (b : g₀.KeepsAt i m r u) : g₀.KeepsAt i m p s := by
  by_cases ne : k = i
  · subst k
    obtain ⟨n,sc,hn⟩ := hw.1.2 _ hm
    exact g₀.keep_le ei hn hm (succ_sub sc) (raise_grade hw comb ei hm hn sc d e j tq ur a b)
  exact g₀.other_up ek ei ne hm d e sp a b

theorem unrelated (ei : g₀.Active i) (ek : g₀.Active k) (ne : k ≠ i) (hm : S.mem m w)
    (hp : π.Has p) (e : g₀.Fork k s t u) (sp : π.Le s p)
    (a : g₀.KeepsAt i m p t) (b : g₀.KeepsAt i m p u) : g₀.KeepsAt i m p s := by
  obtain ⟨ht,hu,g,_,c,v,_⟩ := g₀.fork_spec ek e
  have h := g₀.below ek
  rcases (π.ord.compare_eq_l π.z.1 h (g₀.below ei)).resolve_left ne with l|l
  · obtain ⟨j,jk,sc,f⟩ := g₀.next ek
    obtain ⟨_,_,_,sx,ty,uz,r,_⟩ := g₀.read_fork e sc
    have join := (f.1.2 _ sx.1.1 _ ty.1.1 _ uz.1.1 r).2.2.2.1
    exact g₀.keep_later ei hm hp e.1 ht hu sp (π.succ_le jk sc (g₀.below ei) l)
      ty uz join.1.2.2.1 g a b
  obtain ⟨x,xp⟩ := π.cut (.inr h) hp
  exact (g₀.keep_project ei h l hp hp e.1 ht xp xp c v).mpr a

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
