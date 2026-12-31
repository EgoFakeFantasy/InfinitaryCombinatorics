import Formalizations.CHBracket.SelectionRecords
import Formalizations.CHBracket.SelectionCoordinates
import Formalizations.CHBracket.SelectionSaturation

/-!
# Simultaneous deletion in all classes

The comparison argument for two records uses only the fact that
a witness still present after more deletions was present before.
Consequently the selected records exclude at most one value for
each key and prefix.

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

structure Rules (G K P B α V X R : S.Domain) : Prop where
  records : ∀ r, S.mem r X ↔ Candidate_d (S := S) V B K α r
  test : ∀ D, S.MemberSubset D X → ∀ r, S.mem r X →
    (Rd_entry_d D r R ↔ Eligible_d (S := S) G K P D r)

theorem Coordinates.rules (h : Coordinates (S := S) w k α K A B) (G P V : S.Domain) :
    ∃ X R, Rules (S := S) G K P B α V X R := by
  have zf' := ZFC.models_zf_l h.z
  have kp' := ZF.modelsKP zf'
  obtainₛ Y,b := ⟪𝒫(B)⟫
  obtain ⟨U,u⟩ := KP.kprod_exists_l kp' V k
  obtain ⟨W,t⟩ := KP.kprod_exists_l kp' U Y
  obtainₛ X,a := ⟪r ∈ W | selectionCandidate_sat_l(V,B,K,α,r)⟫
  obtainₛ E,e := ⟪𝒫(X)⟫
  obtain ⟨O,l⟩ := KP.kprod_exists_l kp' E X
  obtainₛ R,r := ⟪z ∈ O | ∃ D p, kpair0_sat_l(z,D,p) ∧ selectionEligible_sat_l(G,K,P,D,p)⟫
  have v : Table E X R (Eligible_d (S := S) G K P) := cut_table kp' l r
  refine ⟨X,R,fun p => (a _).trans ⟨And.right,fun d => ⟨?_,d⟩⟩,
    fun _ s _ m => (v.2 _ _).trans ⟨fun c => c.2.2,fun g => ⟨(e _).mpr s,m,g⟩⟩⟩
  obtain ⟨x,m,i,y,⟨z,c,g⟩,l,_,_,f⟩ := d
  exact (t _).mpr ⟨z,(u _).mpr ⟨x,m,i,(coords h.z h.fn f).2,c⟩,_,(b _).mpr l,g⟩

namespace Rules
variable (rul : Rules (S := S) G K P₀ B α V X R)
include rul

theorem exclusions (v : Saturated (S := S) X R D) : Exclusions (S := S) K α V D := by
  constructor
  · rintro z i y ⟨p,m,t⟩
    obtain ⟨_,b,_,_,f,_,c⟩ := (rul.records _).mp (v.sub _ m)
    obtain ⟨rfl,rfl,rfl⟩ := record_unique t f
    exact ⟨b,c⟩
  rintro z i x y ⟨p,m,t⟩ ⟨q,n,u⟩ d
  obtain ⟨A,E,a,b,c,g,h⟩ := v.comparable m n
  obtain ⟨_,_,j,l⟩ := eligible ((rul.test _ (fun _ e => v.sub _ (a _ e)) _ (v.sub _ m)).mp g) t
  obtain ⟨_,_,j',l'⟩ := eligible ((rul.test _ (fun _ e => v.sub _ (b _ e)) _ (v.sub _ n)).mp h) u
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ j j'
  exact comp_isolated l l' c d

theorem duplicate (Z : S.Models ZFC) (v : Saturated (S := S) X R D)
    (u : S.mem p V) (j : KPair_d S p z s) (sx : S.MemberSubset x B)
    (ai : S.mem α i) (used : Rd_entry_d r i K)
    (b : Realized_d (S := S) G K P₀ z s D i x) :
    ∃ y, Agree_d (S := S) K i x y ∧ Differ_d (S := S) K i x y ∧
      Realized_d (S := S) G K P₀ z s D i y := by
  by_contra no
  have o : Isolated_d (S := S) G K P₀ z s D i x :=
    ⟨b,fun _ a h => by_contra fun e => no ⟨_,a,not_equal.mp e,h⟩⟩
  obtain ⟨l,t⟩ := record Z p i x
  have m := (rul.records _).mpr ⟨p,u,i,x,t,sx,ai,r,used⟩
  have d := v.closed l m ((rul.test _ v.sub _ m).mpr ⟨p,z,s,i,x,t,j,o⟩)
  obtain ⟨_,_,⟨y,g⟩,h⟩ := b
  exact (h _ g).1.2 _ _ _ _ j ⟨l,d,t⟩ (h _ g).2

end Rules
end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
