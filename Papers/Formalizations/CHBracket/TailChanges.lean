import Formalizations.CHBracket.TailSequences

/-!
# Support and elementary extension properties modulo the root

No new tail change can be introduced by taking a meet with a root.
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

theorem refines (hp : S.mem p τ.Q) (hq : S.mem q τ.Q) (e : τ.Le q p) :
    ConeAt_d (S := S) τ.Q π.R p q := by
  obtain ⟨a,g,x,hx,t,d⟩ := e
  intro y hy yq
  obtain ⟨b,v,yb⟩ := τ.root hy
  obtain ⟨c,h,ca,cb⟩ := τ.pair _ _ g v
  obtain ⟨z,m,zc⟩ := π.rebase_to (.inr τ.cut) (τ.has hy) yb (τ.level _ h) cb
  obtain ⟨hz,zy⟩ := π.rebase_le m
  have zq := π.trans hz (τ.has hy) (τ.has hq) zy yq
  have zx := π.rebase_mono t.1 hz zq zc t.2 ca
  exact ⟨z,(τ.live _).mpr ⟨hz,_,h,zc⟩,zy,π.trans hz hx (τ.has hp) zx d⟩

theorem change (ei : g₀.Active i) (ia : ¬ S.mem i τ.α)
    (d : π.Rebase τ.α p q) (v : π.Change q i) : π.Change p i := by
  obtain ⟨j,jk,s,y,hy,qy,o⟩ := v
  obtain ⟨hp,a,_,qa,t⟩ := d
  obtain ⟨x,px⟩ := π.cut (.inr jk) hp
  have ik := g₀.below ei
  have la := π.level_mono (.inr ik) (τ.above ei ia) qa.1
  have aj := π.level_mono (.inr jk)
    (.inr ((next_index π.z.1 (π.ord.mem jk)).mp s).predecessor_mem) la
  have u := π.cut_meet (.inr jk) hp aj t px qy
  refine ⟨j,jk,s,x,px.1.1,px,?_⟩
  intro lx
  obtain ⟨z,yz⟩ := π.cut (.inr ik) hy
  have zx := yz.2.2 _ lx.1 lx u.2.1
  have za := yz.2.2 _ la.1 la u.2.2.1
  have eq := π.anti yz.1.1 hy (u.2.2.2 _ yz.1.1 zx za) yz.2.1
  exact o (eq ▸ yz.1)

theorem no_change (ei : g₀.Active i) (ia : ¬ S.mem i τ.α) (hm : S.mem m w)
    (hp : S.mem p τ.Q) (e : τ.Le q p) (off : ¬ π.Change q i) :
    τ.Keep g₀ i m p q := by
  obtain ⟨a,g,r,hr,t,u⟩ := e
  exact ⟨a,g,r,hr,t,u,g₀.no_change ei hm (τ.has hp) hr u
    (fun x => off (τ.change ei ia t.1 x))⟩

theorem keep_zero (ei : g₀.Active i) (hm : S.mem m w) (em : ∀ a, ¬ S.mem a m)
    (hp : S.mem p τ.Q) (e : τ.Le q p) : τ.Keep g₀ i m p q := by
  obtain ⟨a,g,r,hr,t,u⟩ := e
  exact ⟨a,g,r,hr,t,u,g₀.keep_zero ei hm em (τ.has hp) hr u⟩

theorem keep_le (ei : g₀.Active i) (hm : S.mem m w) (hn : S.mem n w)
    (d : S.MemberSubset m n) (t : τ.Keep g₀ i n p q) : τ.Keep g₀ i m p q := by
  obtain ⟨a,g,r,hr,o,u,x⟩ := t
  exact ⟨a,g,r,hr,o,u,g₀.keep_le ei hn hm d x⟩

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
