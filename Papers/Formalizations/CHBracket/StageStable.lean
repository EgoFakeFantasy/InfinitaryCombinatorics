import Formalizations.CHBracket.StageLabels

/-!
# Local stabilization above a root

A threshold says that for every pair of later labels the comparison
preserving the specified grade holds on a dense set of stronger roots.
It persists under both strengthening and increasing the threshold.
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
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ v₀ l₀ : S.Domain}
namespace ReadingRows
variable {g₀ : Grades π w}

set_predicate Improve_d / stageImprove_m (k B R L α a p q) in S :=
  ⟪∃ b ∈ B, stageSubroot_sat_l(k,B,R,L,α,a,b) ∧ ∃ r ∈ B,
    stageOver_sat_l(k,B,R,L,α,q,b,r) ∧ rd_entry0_sat_l(r,p,R)⟫

set_predicate Retain_d / stageRetain_m (k B R L N α a p q i m) in S :=
  ⟪∃ b ∈ B, stageSubroot_sat_l(k,B,R,L,α,a,b) ∧ ∃ r ∈ B,
    stageOver_sat_l(k,B,R,L,α,q,b,r) ∧ rd_entry0_sat_l(r,p,R) ∧
      keepsAt_sat_l(k,B,R,L,N,i,m,p,r)⟫

set_predicate Settles_d / stageSettles_m (k w B R L N α F i m a n) in S :=
  ⟪∀ b ∈ B, stageSubroot_sat_l(k,B,R,L,α,a,b) → ∀ j ∈ w, ¬ j ∈ n → ∀ l ∈ w, j ∈ l →
    ∀ p ∈ B, ∀ q ∈ B, stageLabel_sat_l(k,B,R,L,α,F,j,p,b) →
      stageLabel_sat_l(k,B,R,L,α,F,l,q,b) → Retain_d(k,B,R,L,N,α,b,p,q,i,m)⟫

set_predicate Steady_d / stageSteady_m (k w B R L E N α F A a n) in S :=
  ⟪∀ i ∈ E, ¬ i ∈ α → ∀ m ∈ w, rd_entry0_sat_l(i,m,A) →
    Settles_d(k,w,B,R,L,N,α,F,i,m,a,n)⟫

set_predicate Realize_d / stageRealize_m (k w B R L E N α F d n A r) in S :=
  ⟪∃ a ∈ B, stageSubroot_sat_l(k,B,R,L,α,d,a) ∧ ∃ j ∈ w, ¬ j ∈ n ∧
    ∃ p ∈ B, stageLabel_sat_l(k,B,R,L,α,F,j,p,a) ∧
      stageOver_sat_l(k,B,R,L,α,p,a,r) ∧ Steady_d(k,w,B,R,L,E,N,α,F,A,a,j)⟫

abbrev Improves (π : Filtration S) (α a p q) :=
  Improve_d (S := S) π.k π.B π.R π.L α a p q

variable (g₀ : Grades π w)
abbrev Retains (α a p q i m) :=
  Retain_d (S := S) π.k π.B π.R π.L g₀.N α a p q i m
abbrev Settles (α F i m a n) :=
  Settles_d (S := S) π.k w π.B π.R π.L g₀.N α F i m a n
abbrev Steady (α F A a n) :=
  Steady_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N α F A a n
abbrev Realize (α F d n A r) :=
  Realize_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N α F d n A r

theorem settles_down (la : π.Level α a) (e : Settles g₀ α F i m a n)
    (h : Subroot π α a b) (v : S.MemberSubset n l) : Settles g₀ α F i m b l :=
  fun _ x u _ y r => e _ x (sub_trans π la h u) _ y (fun t => r (v _ t))

theorem steady_down (la : π.Level α a) (e : Steady g₀ α F A a n)
    (h : Subroot π α a b) (v : S.MemberSubset n l) : Steady g₀ α F A b l :=
  fun _ ei d _ hm u => settles_down g₀ la (e _ ei d _ hm u) h v

theorem realize_down (ld : π.Level α d₀) (e : Realize g₀ α F d₀ n A r)
    (l : π.Rebase α r s) : Realize g₀ α F d₀ n A s := by
  obtain ⟨a,_,da,j,hj,jn,p,hp,t,u,v⟩ := e
  obtain ⟨_,b,_,sb,_⟩ := id l
  have ab : Subroot π α a b := ⟨sb.1,π.mono (π.rebase_le l).1 l.1 (π.rebase_le l).2 sb u.2⟩
  exact ⟨b,sb.1.1,sub_trans π ld da ab,j,hj,jn,p,hp,label_down π t ab,
    ⟨π.rebase_trans u.1 l,sb⟩,steady_down g₀ da.1 v ab (fun _ a => a)⟩

end ReadingRows
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
