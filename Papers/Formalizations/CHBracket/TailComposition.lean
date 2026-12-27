import Formalizations.CHBracket.TailOrder

/-!
# Composing witnesses in the quotient

Strengthen the two root witnesses to a common member of the filter, then
use the interval property for a protected comparison.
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

namespace TailSystem
variable (τ : TailSystem π)

theorem compose (ga : S.mem a τ.G) (gb : S.mem b τ.G)
    (v : Over π τ.α q a x) (u : Over π τ.α r b y) (yq : π.Le y q) :
    ∃ c z, S.mem c τ.G ∧ Over π τ.α r c z ∧ Over π τ.α y c z ∧ π.Le z x := by
  obtain ⟨c,g,ca,cb⟩ := τ.pair _ _ ga gb
  obtain ⟨z,t,s⟩ := lower_over π τ.cut u ⟨τ.level _ g,cb⟩
  obtain ⟨hz,zy⟩ := π.rebase_le t.1
  have zq := π.trans hz t.1.1 v.1.1 zy yq
  exact ⟨c,z,g,s,t,π.rebase_mono v.1 hz zq t.2 v.2 ca⟩

theorem trans (hp : S.mem p τ.Q) (l : τ.Le q p) (d : τ.Le r q) : τ.Le r p := by
  obtain ⟨a,ga,x,hx,v,xp⟩ := l
  obtain ⟨b,gb,y,_,u,yq⟩ := d
  obtain ⟨c,z,g,s,t,zx⟩ := τ.compose ga gb v u yq
  have hz := (π.rebase_le t.1).1
  exact ⟨c,g,z,hz,s,π.trans hz hx (τ.has hp) zx xp⟩

theorem keep_trans (iv : g₀.Intervals) (ei : g₀.Active i) (ia : ¬ S.mem i τ.α)
    (hm : S.mem m w) (hp : S.mem p τ.Q) (l : τ.Keep g₀ i m p q) (d : τ.Keep g₀ i m q r) :
    τ.Keep g₀ i m p r := by
  obtain ⟨a,ga,x,hx,v,xp,k⟩ := l
  obtain ⟨b,gb,y,_,u,yq,j⟩ := d
  obtain ⟨c,z,g,s,t,zx⟩ := τ.compose ga gb v u yq
  have hz := (π.rebase_le t.1).1
  have qz := g₀.keep_trans ei hm j (g₀.rebase_keep ei hm (τ.above ei ia) t.1)
  have xz := iv _ ei _ hm _ v.1.1 _ hx _ hz (π.rebase_le v.1).2 zx qz
  exact ⟨c,g,z,hz,s,π.trans hz hx (τ.has hp) zx xp,g₀.keep_trans ei hm k xz⟩

theorem common (hp : S.mem p τ.Q) (hq : S.mem q τ.Q) (l : τ.Le q p) (d : τ.Le r q)
    (ga : S.mem a τ.G) (v : Over π τ.α r a x) :
    ∃ c y z, S.mem c τ.G ∧ Over π τ.α q c y ∧ Over π τ.α r c z ∧
      π.Le y p ∧ π.Le z y ∧ π.Rebase τ.α x z := by
  obtain ⟨b,gb,u,hu,t,up⟩ := l
  obtain ⟨e,ge,j,_,o,jq⟩ := d
  obtain ⟨f,w',gf,rw,_,wu⟩ := τ.compose gb ge t o jq
  obtain ⟨c,g,cf,ca⟩ := τ.pair _ _ gf ga
  obtain ⟨z,xz,rz⟩ := lower_over π τ.cut v ⟨τ.level _ g,ca⟩
  have zw := over_weaker π rw rz cf
  obtain ⟨hz,zl⟩ := π.rebase_le zw.1
  have zu := π.trans hz zw.1.1 hu zl wu
  have zq := π.trans hz hu (τ.has hq) zu (π.rebase_le t.1).2
  have cb := π.mono hz hu zu rz.2 t.2
  obtain ⟨y,uy,qy⟩ := lower_over π τ.cut t ⟨τ.level _ g,cb⟩
  obtain ⟨hy,yl⟩ := π.rebase_le uy.1
  exact ⟨c,y,z,g,qy,rz,π.trans hy hu (τ.has hp) yl up,
    π.rebase_mono qy.1 hz zq rz.2 qy.2 (π.refl (τ.level _ g).1),xz.1⟩

theorem keep_interval (iv : g₀.Intervals) (ei : g₀.Active i) (ia : ¬ S.mem i τ.α)
    (hm : S.mem m w) (hp : S.mem p τ.Q) (hq : S.mem q τ.Q)
    (l : τ.Le q p) (d : τ.Le r q) (e : τ.Keep g₀ i m p r) :
    τ.Keep g₀ i m q r := by
  obtain ⟨a,ga,x,_,v,_,k⟩ := e
  obtain ⟨c,y,z,g,t,u,yp,zy,f⟩ := τ.common hp hq l d ga v
  have h := τ.above ei ia
  obtain ⟨hy,yq⟩ := π.rebase_le t.1
  have hz := (π.rebase_le u.1).1
  have pz := g₀.keep_trans ei hm k (g₀.rebase_keep ei hm h f)
  have yz := iv _ ei _ hm _ (τ.has hp) _ hy _ hz yp zy pz
  exact ⟨c,g,z,hz,u,π.trans hz hy (τ.has hq) zy yq,
    g₀.keep_trans ei hm (g₀.rebase_keep ei hm h t.1) yz⟩

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
