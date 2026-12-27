import Formalizations.CHBracket.HeightInterpretation

/-!
# Local avoidance and common refinements

If a condition cannot be avoided below a prefix, it meets
each child of the original condition there. Successively refine
the prefix so that both meetings hold over a common base.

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
namespace Heights
variable {D₂ G₂ C₂ H₃ N₂ h₁ H' M₁ A₁ A₂ v₀ c₁ k' i₂ U₂ W₁ R₂ w' r₁ u₁ G' h₂ d : S.Domain}

set_predicate Escape_d / heightEscape_m (k B R L i j p t d) in S :=
  ⟪∃ c ∈ B, level_sat_l(k,B,L,i,c) ∧ rd_entry0_sat_l(c,d,R) ∧
    ∃ v ∈ B, refinesRows_sat_l(k,B,R,L,i,j,c,p,v) ∧ disjointRows_sat_l(B,R,v,t)⟫

theorem heightEscape_delta {h} (k B R L i j p t d : Term h) :
    (heightEscape_m k B R L i j p t d).IsDelta0 :=
  .existsMem _ <| .conj (level_delta ..) <| .conj (rd_entry0_delta_l ..) <|
    .existsMem _ <| .conj (refinesRows_delta ..) (disjointRows_delta ..)

abbrev Escape (π : Filtration S) (i j p t d) := Escape_d (S := S) π.k π.B π.R π.L i j p t d

theorem meets (jk : S.mem j π.k) (ij : S.mem i j)
    (lp : π.Level j p) (lt : π.Level j t)
    (bad : ¬ Escape π i j p t d)
    (lq : π.Level j q) (qp : π.Le q p) (qx : π.Cut i q x)
    (la : π.Level i a) (ax : π.Le a x) (ad : π.Le a d) :
    ∃ u b, π.Level j u ∧ π.Le u q ∧ π.Le u t ∧ π.Cut i u b ∧ π.Le b a := by
  have ik := π.ord.transitive _ jk _ ij
  obtain ⟨v,m,va⟩ := π.extend (.inr ik) lq.1 qx la ax
  have lv := π.at_level (.inr jk) lq (π.level_mono (.inr jk) (.inr ij) la) m
  have comp : ∃ y, π.Has y ∧ π.Le y v ∧ π.Le y t := by
    by_contra no
    exact bad ⟨a,la.1,la,ad,v,lv.1,⟨lv,va,π.trans m.1 lq.1 lp.1 m.2.1 qp⟩,
      fun _ h u r => no ⟨_,h,u,r⟩⟩
  obtain ⟨y,hy,yv,yt⟩ := comp
  obtain ⟨u,yu⟩ := π.cut (.inr jk) hy
  obtain ⟨b,ub⟩ := π.cut (.inr ik) yu.1.1
  have uv := yu.2.2 _ lv.1 lv yv
  exact ⟨u,b,yu.1,π.trans yu.1.1 m.1 lq.1 uv m.2.1,yu.2.2 _ lt.1 lt yt,ub,
    π.mono yu.1.1 lv.1 uv ub va⟩

theorem both_meet (jk : S.mem j π.k) (ij : S.mem i j)
    (lp : π.Level j p) (lt : π.Level j t) (ld : π.Level i d)
    (bad : ¬ Escape π i j p t d)
    (lq : π.Level j q) (lr : π.Level j r) (qp : π.Le q p) (rp : π.Le r p)
    (qx : π.Cut i q x) (rx : π.Cut i r x) (dx : π.Le d x) :
    ∃ u v b c, π.Level j u ∧ π.Level j v ∧ π.Le u q ∧ π.Le v r ∧ π.Le u t ∧ π.Le v t ∧
      π.Cut i u b ∧ π.Cut i v c ∧ π.Le c b ∧ π.Le c d := by
  obtain ⟨u,b,lu,uq,ut,ub,bd⟩ := meets jk ij lp lt bad lq qp qx ld dx (π.refl ld.1)
  obtain ⟨v,c,lv,vr,vt,vc,cb⟩ := meets jk ij lp lt bad lr rp rx ub.1
    (π.trans ub.1.1 ld.1 rx.1.1 bd dx) bd
  exact ⟨u,v,b,c,lu,lv,uq,vr,ut,vt,ub,vc,cb,π.trans vc.1.1 ub.1.1 ld.1 cb bd⟩

end Heights
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
