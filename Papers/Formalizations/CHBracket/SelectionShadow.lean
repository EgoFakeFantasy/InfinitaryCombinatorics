import Formalizations.CHBracket.SelectionConstruction
import Formalizations.CHBracket.ArrayComposition

/-!
# Finite images cut from the sequence of full addresses

Encode the images by a graph on pairs consisting of a depth and a
word. The links of the construction translate into prefix coherence.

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

set_predicate Shadow_d / selectionShadow_m (R n x l y) in S :=
  ⟪∃ z F G u, rd_entry0_sat_l(n,z,R) ∧ selectionCode_sat_l(z,l,F,G) ∧
    selectionJoined_sat_l(F,G,x,u) ∧ historyTrunc_sat_l(l,u,y)⟫

def Shadows (R Z₀ : S.Domain) : Prop :=
  ∀ n x l y, Image_d (S := S) Z₀ n x l y ↔ Shadow_d (S := S) R n x l y

namespace Construction
variable {Z : S.Models ZFC} (v₀ : Construction Z w k α H K T D N H₀ n₀ s a b w R)
include v₀

theorem info (e : Rd_entry_d n z R) (p : Code_d (S := S) z l F G) :
    S.mem n w ∧ S.mem l w ∧ (n = l ∨ S.mem n l) ∧
      (∃ X, Labels_d (S := S) k D K α N H₀ n₀ s n X F G) ∧
      Compared_d (S := S) k D K α H T a b l F G := by
  obtain ⟨_,hl,X,_,_,q,d,_,g,h⟩ := v₀.stage _ _ e
  obtain ⟨rfl,rfl,rfl⟩ := code_unique p q
  exact ⟨(v₀.dom _).mpr ⟨_,e⟩,hl,d,⟨X,g⟩,h⟩

theorem valid (v : Shadow_d (S := S) R n x l y) :
    S.mem n w ∧ S.MemberSubset x n ∧ S.mem l w ∧ S.MemberSubset y l ∧ (n = l ∨ S.mem n l) := by
  obtain ⟨_,_,_,_,e,p,j,t⟩ := v
  obtain ⟨hn,hl,d,⟨_,f⟩,_⟩ := v₀.info e p
  exact ⟨hn,joined_input Z f j,hl,trunc_sub t,d⟩

theorem encode (hw : S.IsOmega w) : ∃ Z₀, Shadows (S := S) R Z₀ := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtain ⟨X,h,_⟩ := words Z hw
  obtain ⟨V,v⟩ := KP.kprod_exists_l kp' w X
  obtain ⟨Y,t⟩ := KP.kprod_exists_l kp' V V
  obtainₛ U,q := ⟪z ∈ Y | ∃ e r, kpair0_sat_l(z,e,r) ∧ ∃ n x l y,
    kpair0_sat_l(e,n,x) ∧ kpair0_sat_l(r,l,y) ∧ selectionShadow_sat_l(R,n,x,l,y)⟫
  refine ⟨U,coded_images Z v h (R₀ := Shadow_d (S := S) R) (cut_table kp' t q) ?_⟩
  intro _ _ _ _ g
  obtain ⟨a',b',c,d,_⟩ := v₀.valid g
  exact ⟨a',b',c,d⟩

theorem levels (ow : S.IsOrdinal w) (h : Shadows (S := S) R Z₀) :
    Levels_d (S := S) w Z₀ := by
  refine ⟨?_,fun _ _ _ _ e => v₀.valid ((h _ _ _ _).mp e),?_,?_⟩
  · intro n hn x sx
    obtain ⟨z,e⟩ := (v₀.dom _).mp hn
    obtain ⟨l,_,_,F,G,r,_,_,f,_⟩ := v₀.stage _ _ e
    obtain ⟨u,j⟩ := joined Z f sx
    obtain ⟨y,t⟩ := truncate Z l u
    exact ⟨l,y,(h _ _ _ _).mpr ⟨z,F,G,u,e,r,j,t⟩⟩
  · intro n x y l m u v p q
    obtain ⟨_,_,_,_,e,c,j,t⟩ := (h _ _ _ _).mp p
    obtain ⟨_,_,_,_,e',c',j',t'⟩ := (h _ _ _ _).mp q
    obtain rfl := v₀.fn.2 _ _ _ e e'
    obtain ⟨rfl,rfl,rfl⟩ := code_unique c c'
    refine ⟨rfl,?_⟩
    rintro rfl
    obtain ⟨_,_,_,⟨_,f⟩,_⟩ := v₀.info e c
    obtain rfl := joined_unique Z f j j'
    exact prefix_unique Z t t'
  intro n x l u m y r v p q nm
  obtain ⟨_,_,_,_,e,c,j,t⟩ := (h _ _ _ _).mp p
  obtain ⟨_,_,_,_,e',c',j',t'⟩ := (h _ _ _ _).mp q
  obtain ⟨lr,d⟩ := (v₀.link _ _ _ _ nm e e').2 _ _ _ _ _ _ c c'
  have hr := (v₀.info e' c').2.1
  exact ⟨lr,fun g => trunc_between ((ow.mem hr).transitive.memberSubset lr) t'
    (near_trunc (d _ _ _ _ g j j') t)⟩

end Construction

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
