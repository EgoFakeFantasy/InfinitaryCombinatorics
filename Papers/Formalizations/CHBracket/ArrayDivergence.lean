import Formalizations.CHBracket.ArrayOrientation
import Formalizations.CHBracket.ArraySplitting

/-!
# Reading a common fork from a first disagreement

Only the projections through the splitting coordinate have to agree
at the parents. Projecting the canonical fork supplies a common
upper fork for the two actual descendant conditions.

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

theorem cut_fork (ei : g₀.Active i) (jk : S.mem j π.k) (sc : S.SuccessorOf j i)
    (f : g₀.Fork i p q r) (pa : π.Cut j p a) (qb : π.Cut j q b) (rc : π.Cut j r c) :
    g₀.Fork i a b c := by
  obtain ⟨_,_,_,pa',qb',rc',t,_,_⟩ := g₀.read_fork f sc
  obtain rfl := π.unique pa pa'
  obtain rfl := π.unique qb qb'
  obtain rfl := π.unique rc rc'
  have z := ((g₀.rules ei sc).2.1.2 _ pa.1.1 _ qb.1.1 _ rc.1.1 t).2.2.2.1
  exact ⟨pa.1.1,j,jk,(next_index π.z.1 (π.ord.mem jk)).mpr sc,
    a,pa.1.1,b,qb.1.1,c,rc.1.1,π.self pa.1,π.self qb.1,π.self rc.1,t,
    ⟨qb.1.1,z.1.1,π.refl qb.1.1,fun _ _ _ h => h⟩,
    ⟨rc.1.1,z.1.2.1,π.refl rc.1.1,fun _ _ _ h => h⟩⟩

theorem ReadingTree.divergence (v₀ : ReadingTree τ g₀ H p K T)
    (a : Node_d (S := S) T n x q) (b : Node_d (S := S) T n y r)
    (g : Agree_d (S := S) K i x y) (d : Before_d (S := S) K i x y) : Split g₀ i q r := by
  obtain ⟨l,e,lx,ly,h⟩ := d
  have ln := (v₀.point b).2.1 _ ly
  have hl := (coords π.z v₀.schedule.1 e).1
  have ei := v₀.active e
  obtain ⟨j,jk,sc,_⟩ := g₀.next ei
  obtain ⟨u,tu⟩ := truncate π.z l x
  obtain ⟨v,tv⟩ := truncate π.z l y
  obtain ⟨s,us⟩ := v₀.node hl (trunc_sub tu)
  obtain ⟨t,vt⟩ := v₀.node hl (trunc_sub tv)
  obtain ⟨c,cs⟩ := π.cut (.inr jk) (v₀.condition us)
  have ct := v₀.aligned us vt jk (before_cut π.z sc g tu tv h) cs
  obtain ⟨s₀,s₁,f⟩ := g₀.fork ei (v₀.condition us)
  obtain ⟨t₀,t₁,k⟩ := g₀.fork ei (v₀.condition vt)
  obtain ⟨hs₀,hs₁,_⟩ := g₀.fork_spec ei f
  obtain ⟨_,ht₁,_⟩ := g₀.fork_spec ei k
  obtain ⟨c₀,g₁⟩ := π.cut (.inr jk) hs₀
  obtain ⟨c₁,g₂⟩ := π.cut (.inr jk) hs₁
  have g₃ := (same_split ei jk sc.predecessor_mem f k cs ct).2 _ g₂
  exact ⟨c,c₀,c₁,cut_fork ei jk sc f cs g₁ g₂,
    π.trans (v₀.condition a) hs₀ g₁.1.1 ((v₀.side us a ln tu e f).2 lx) g₁.2.1,
    π.trans (v₀.condition b) ht₁ g₃.1.1 ((v₀.side vt b ln tv e k).1 ly) g₃.2.1⟩

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
