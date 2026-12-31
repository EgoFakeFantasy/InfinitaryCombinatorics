import Formalizations.CHBracket.TestingStamp
import Formalizations.CHBracket.ArrayComposition
import Formalizations.CHBracket.TestingSequence

/-!
# The test encoding is an ordered pruning

Putting the flags in fixed slots preserves all lower-axis
agreements. Strict growth of the data positions also preserves
the orientation of each first difference on an axis.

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

namespace Testing
open Arrays.Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}
variable {𝒰 𝒱 ℓ ϕ χ ι Δ₀ Ω₀ Ω₁ ι' θ' N₀ Q₂ N₁ Z₂ k₁ d₁ e₁ f₁ g₁ k' w' i₂ k₂ m₁ F₂ G₂ S₀ S₁ R₁ R₂ D₂ : S.Domain}

def Stamps (F Z₀ : S.Domain) :=
  ∀ n x l y, Image_d (S := S) Z₀ n x l y ↔ Stamp_d (S := S) F n x l y

theorem Spaced.images (Z : S.Models ZFC) (hw : S.IsOmega w) (f : Spaced (S := S) w F) :
    ∃ Z₀, Stamps (S := S) F Z₀ := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtain ⟨X,h,_⟩ := words Z hw
  obtain ⟨V,v⟩ := KP.kprod_exists_l kp' w X
  obtain ⟨Y,t⟩ := KP.kprod_exists_l kp' V V
  obtainₛ L,q := ⟪z ∈ Y | ∃ e r, kpair0_sat_l(z,e,r) ∧ ∃ n x l y,
    kpair0_sat_l(e,n,x) ∧ kpair0_sat_l(r,l,y) ∧ testingStamp_sat_l(F,n,x,l,y)⟫
  refine ⟨L,coded_images Z v h (R₀ := Stamp_d (S := S) F) (cut_table kp' t q) ?_⟩
  intro n x l y g
  have c := coords Z f.fn g.1
  exact ⟨c.1,g.2.1,c.2,stamp_sub g⟩

theorem Spaced.levels (Z : S.Models ZFC) (ow : S.IsOrdinal w) (f : Spaced (S := S) w F)
    (z' : Stamps (S := S) F Z₀) : Levels_d (S := S) w Z₀ := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n hn x sx
    obtain ⟨l,_,g⟩ := f.fn.2.1 _ hn
    obtain ⟨y,h⟩ := stamp Z g sx
    exact ⟨l,y,(z' _ _ _ _).mpr h⟩
  · intro n x l y h
    have g := (z' _ _ _ _).mp h
    have b := coords Z f.fn g.1
    exact ⟨b.1,g.2.1,b.2,stamp_sub g,.inr (f.late g.1)⟩
  · intro n x y l m u v e d
    have p := (z' _ _ _ _).mp e
    have q := (z' _ _ _ _).mp d
    obtain rfl := fixed Z f.fn p.1 q.1
    refine ⟨rfl,?_⟩
    rintro rfl
    exact Z.1.eq_of_same_members _ _ (fun _ => (p.2.2 _).trans (q.2.2 _).symm)
  intro n x l u m y r v e d nm
  have p := (z' _ _ _ _).mp e
  have q := (z' _ _ _ _).mp d
  exact ⟨f.lt Z ow nm p.1 q.1,f.stamp_cut Z ow p q nm⟩

namespace Sequence
variable (v₀ : Sequence (S := S) w R U F)
include v₀

theorem before (p₀ : Program (S := S) w k α K E D R)
    (p : Stamp_d (S := S) F n x l u) (q : Stamp_d (S := S) F n y l v)
    (e : Before_d (S := S) K i x y) : Before_d (S := S) D i u v := by
  have ow := p₀.hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l p₀.z))
  obtain ⟨r,d,hx,hy,h⟩ := e
  obtain ⟨t,_,g⟩ := v₀.seq.fn.2.1 _ (coords p₀.z p₀.host d).1
  have tl := v₀.seq.lt p₀.z ow (q.2.1 _ hy) g q.1
  refine ⟨t,v₀.data p₀ g d,mt (v₀.seq.stamp_digit p₀.z ow p g tl).mp hx,
    (v₀.seq.stamp_digit p₀.z ow q g tl).mpr hy,?_⟩
  intro s st b
  exact digit_same p q fun _ j => h _ (v₀.seq.reflect p₀.z ow j g st) (v₀.axis p₀ j b)

theorem pruning (p₀ : Program (S := S) w k α K E D R)
    (z' : Stamps (S := S) F Z₀) : Pruning (S := S) k w K D Z₀ := by
  have ow := p₀.hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l p₀.z))
  refine ⟨v₀.seq.levels p₀.z ow z',?_⟩
  intro n x y l u v e d i _ a
  have p := (z' _ _ _ _).mp e
  have q := (z' _ _ _ _).mp d
  exact ⟨fun _ m _ b => digit_same p q fun _ j => a _ m _ (v₀.axis p₀ j b),v₀.before p₀ p q⟩

end Sequence

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
