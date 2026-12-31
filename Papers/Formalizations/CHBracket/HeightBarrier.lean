import Formalizations.CHBracket.HeightPrefixes
import Formalizations.CHBracket.HeightInterpretation

/-!
# A uniform height barrier at every active successor

After refining an initial segment, one bound works against every
tall condition. For each such condition, prefixes which allow a
disjoint extension are dense below the chosen initial segment.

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

set_predicate Blocks_d / heightBlocks_m (k w B R L H i j p a) in S :=
  ⟪∃ n ∈ w, ∃ b ∈ B, level_sat_l(k,B,L,i,b) ∧ rd_entry0_sat_l(b,a,R) ∧
    ∀ t ∈ B, level_sat_l(k,B,L,j,t) → cell_sat_l(H,i,n,t,t) →
      ∀ d ∈ B, level_sat_l(k,B,L,i,d) → rd_entry0_sat_l(d,b,R) →
        heightEscape_sat_l(k,B,R,L,i,j,p,t,d)⟫

set_predicate Barrier_d / heightBarrier_m (k w B R L E H) in S :=
  ⟪∀ i ∈ E, ∀ j ∈ k, nextIndex_sat_l(i,j) → ∀ p ∈ B, level_sat_l(k,B,L,j,p) →
    ∀ x ∈ B, restrict_sat_l(k,B,R,L,i,p,x) → ∀ a ∈ B,
      level_sat_l(k,B,L,i,a) → rd_entry0_sat_l(a,x,R) → Blocks_d(k,w,B,R,L,H,i,j,p,a)⟫

theorem heightBlocks_delta {h} (k w B R L H i j p a : Term h) :
    (heightBlocks_m k w B R L H i j p a).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (level_delta ..) <| .conj (rd_entry0_delta_l ..) <|
    .forallMem _ <| .imp (level_delta ..) <| .imp (cell_delta ..) <|
      .forallMem _ <| .imp (level_delta ..) <| .imp (rd_entry0_delta_l ..) (heightEscape_delta ..)

theorem heightBarrier_delta {h} (k w B R L E H : Term h) :
    (heightBarrier_m k w B R L E H).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .imp (nextIndex_delta ..) <|
    .forallMem _ <| .imp (level_delta ..) <| .forallMem _ <| .imp (restrict_delta ..) <|
      .forallMem _ <| .imp (level_delta ..) <| .imp (rd_entry0_delta_l ..) (heightBlocks_delta ..)

theorem Slice.blocks (v₁ : Grading.Slice Δ i j) (hw : S.IsOmega w)
    (h : Rules_d (S := S) w π.B π.R E M H) (ei : S.mem i E)
    (lp : π.Level j p) (px : π.Cut i p x) (la : π.Level i a) (ax : π.Le a x) :
    Blocks_d (S := S) π.k w π.B π.R π.L H i j p a := by
  obtain ⟨q,r,o⟩ := v₁.split lp
  obtain ⟨_,lq,lr,k',_,u,qx,rx⟩ := v₁.split_spec o
  obtain rfl := π.unique px u
  obtain ⟨p',q',r',cp,cq,cr,g⟩ := v₁.split_out o
  obtain ⟨x',s,_,_,f,_⟩ := v₁.tr.duo_read g
  obtain ⟨n,hn,b,lb,ba,low⟩ := prefix_bound v₁ hw cp f px la ax
  refine ⟨n,hn,b,lb.1,lb,ba,?_⟩
  intro t _ lt cert d _ ld db
  obtain ⟨t',ht,ct⟩ := v₁.choose lt
  have high := rank v₁ hw h ei hn ht ct cert
  have dx := π.trans ld.1 la.1 px.1.1 (π.trans ld.1 lb.1 la.1 db ba) ax
  by_contra bad
  obtain ⟨u,v,y,z,lu,lv,uq,vr,ut,vt,uy,vz,zy,zd⟩ := both_meet v₁.jk
    v₁.succ.predecessor_mem lp lt ld bad lq lr k'.1.1 k'.1.2.1 qx rx dx
  obtain ⟨z',hz,cz,a'⟩ := prefix_tall v₁ f g cq cr ct high lu lv uq vr ut vt uy vz zy
  exact low _ _ hz cz (π.trans vz.1.1 ld.1 lb.1 zd db) a'

theorem barrier (v₁ : Grading π P F E M N) (count : CountableModels.SetForcing.Enumerated S)
    (hw : S.IsOmega w) (h : Rules_d (S := S) w π.B π.R E M H) :
    Barrier_d (S := S) π.k w π.B π.R π.L E H := by
  intro i ei j jk sc p _ lp x _ px a _ la ax
  obtain ⟨u⟩ := v₁.slice count ei jk ((next_index π.z.1 (π.ord.mem jk)).mp sc)
  exact Slice.blocks u hw h ei lp px la ax

end Heights
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
