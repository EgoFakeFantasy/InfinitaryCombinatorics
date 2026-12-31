import Formalizations.CHBracket.SelectionDepth
import Formalizations.CHBracket.SelectionPairs

/-!
# Simultaneous decisions in both directions

The first pair can be chosen before fixing the final depth.
At a sufficiently deep common level the original partition already
decides both directed colors for each member of the finite list.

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

namespace Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}

set_predicate Captured_d / selectionCaptured_m (α H K T u v a b y n) in S :=
  ⟪∃ x z, selectionUnion_sat_l(x,u,y) ∧ selectionUnion_sat_l(z,v,y) ∧
    selectionAtColor_sat_l(α,H,K,T,n,x,z,a) ∧ selectionAtColor_sat_l(α,H,K,T,n,z,x,b)⟫

theorem capture (t : ReadingTree τ g₀ H p K T) (sq : Square (S := S) τ.Q π.R W V)
    (part : Partition_d (S := S) d W V H) (c : Arrays.Represents (S := S) w τ.α H K T C)
    (h : Both_d (S := S) C u v y a b) :
    ∃ n, S.mem n w ∧ Captured_d (S := S) τ.α H K T u v a b y n := by
  obtain ⟨x,z,s,r,e,f⟩ := h
  obtain ⟨i,i'⟩ := ((c _ _ _).mp e).2.2
  obtain ⟨j,j'⟩ := ((c _ _ _).mp f).2.2
  have hi : S.mem i w := by
    obtain ⟨_,_,_,_,g⟩ := i'
    exact t.decision_depth g
  have hj : S.mem j w := by
    obtain ⟨_,_,_,_,g⟩ := j'
    exact t.decision_depth g
  obtain ⟨n,hn,l,m,_⟩ := later_three π.z t.omega hi hj hj
  exact ⟨n,hn,x,z,s,r,extend_decision t sq part hn l i',extend_decision t sq part hn m j'⟩

theorem deeper_capture (t : ReadingTree τ g₀ H p K T) (sq : Square (S := S) τ.Q π.R W V)
    (part : Partition_d (S := S) d W V H) (hm : S.mem m w) (nm : S.mem n m)
    (e : Captured_d (S := S) τ.α H K T u v a b y n) :
    Captured_d (S := S) τ.α H K T u v a b y m := by
  obtain ⟨x,z,s,r,l,g⟩ := e
  exact ⟨x,z,s,r,extend_decision t sq part hm nm l,extend_decision t sq part hm nm g⟩

theorem rectangles (t : ReadingTree τ g₀ H p K T) (sq : Square (S := S) τ.Q π.R W V)
    (part : Partition_d (S := S) d W V H) (c : Arrays.Represents (S := S) w τ.α H K T C)
    (hn : S.mem n w) (fin : Finite_d (pairing π.z) w Y)
    (all : ∀ y, S.mem y Y → Both_d (S := S) C u v y a b) :
    ∃ m, S.mem m w ∧ S.mem n m ∧
      ∀ y, S.mem y Y → Captured_d (S := S) τ.α H K T u v a b y m := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  let α := τ.α
  obtain ⟨X,h⟩ := KP.kprod_exists_l kp' Y w
  obtainₛ R,r := ⟪z ∈ X | ∃ y l, kpair0_sat_l(z,y,l) ∧
    selectionCaptured_sat_l(α,H,K,T,u,v,a,b,y,l)⟫
  have d' : Table Y w R (Captured_d (S := S) τ.α H K T u v a b) := cut_table kp' h r
  obtain ⟨m,hm,nm,g⟩ := finite_depth π.z t.omega hn fin (R := R) (by
    intro y l
    obtain ⟨j,hj,o⟩ := capture t sq part c (all _ l)
    exact ⟨j,hj,(d'.2 _ _).mpr ⟨l,hj,o⟩⟩)
  refine ⟨m,hm,nm,?_⟩
  intro y l
  obtain ⟨j,jm,e⟩ := g _ l
  exact deeper_capture t sq part hm jm ((d'.2 _ _).mp e).2.2

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
