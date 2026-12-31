import Formalizations.CHBracket.QuotientSquare
import Formalizations.CHBracket.TailOrder

/-!
# Saturating a set of deletion rules by comparable witnesses

A record r can be selected when a set A of previously selected
records satisfies R(A,r). We only need the witnessing sets for
two records to be comparable. A maximal chain of supported sets
provides this directly, without assigning an ordinal rank to each
deletion.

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

set_predicate Supported_d / selectionSupported_m (X R F) in S :=
  ⟪(∀ A ∈ F, ∀ B ∈ F, compare_sat_l(A,B)) ∧
    ∀ A ∈ F, A ⊆ X ∧ ∀ r ∈ A, ∃ B ∈ F, rd_entry0_sat_l(B,r,R)⟫

structure Saturated (X R D : S.Domain) : Prop where
  sub : S.MemberSubset D X
  closed : ∀ r, S.mem r X → Rd_entry_d D r R → S.mem r D
  comparable : ∀ {r s}, S.mem r D → S.mem s D →
    ∃ A B, S.MemberSubset A D ∧ S.MemberSubset B D ∧ Compare_d (S := S) A B ∧
      Rd_entry_d A r R ∧ Rd_entry_d B s R

theorem union_supported (Z : S.Models ZFC)
    (g : ∀ F, S.mem F C → Supported_d (S := S) X R F) (d : Chain S C) :
    ∃ G, Supported_d (S := S) X R G ∧ ∀ F, S.mem F C → S.MemberSubset F G := by
  have zf' := ZFC.models_zf_l Z
  obtainₛ G,t := ⟪⋃ C⟫
  have s : ∀ F, S.mem F C → S.MemberSubset F G := fun _ m _ e => (t _).mpr ⟨_,m,e⟩
  refine ⟨G,⟨?_,?_⟩,s⟩
  · intro A a B b
    obtain ⟨F,m,l⟩ := (t _).mp a
    obtain ⟨H,n,u⟩ := (t _).mp b
    rcases d _ m _ n with v|v
    · exact (g _ n).1 _ (v _ l) _ u
    exact (g _ m).1 _ l _ (v _ u)
  intro A a
  obtain ⟨F,m,l⟩ := (t _).mp a
  obtain ⟨v,h⟩ := (g _ m).2 _ l
  refine ⟨v,?_⟩
  intro r e
  obtain ⟨B,b,y⟩ := h _ e
  exact ⟨B,s _ m _ b,y⟩

theorem supported_max (Z : S.Models ZFC) (X R : S.Domain) :
    ∃ F, Supported_d (S := S) X R F ∧
      ∀ G, Supported_d (S := S) X R G → S.MemberSubset F G → S.MemberSubset G F := by
  have zf' := ZFC.models_zf_l Z
  obtainₛ U,u := ⟪𝒫(X)⟫
  obtainₛ V,v := ⟪𝒫(U)⟫
  obtainₛ W,t := ⟪F ∈ V | selectionSupported_sat_l(X,R,F)⟫
  have c : ∀ F, S.mem F W ↔ Supported_d (S := S) X R F :=
    fun F => (t F).trans ⟨And.right,fun h =>
      ⟨(v _).mpr fun _ m => (u _).mpr (h.2 _ m).1,h⟩⟩
  obtain ⟨F,h,a⟩ := Cuts.maximal Z W (by
    intro C m l
    obtain ⟨G,g,b⟩ := union_supported Z (fun _ e => (c _).mp (m _ e)) l
    exact ⟨G,(c _).mpr g,b⟩)
  exact ⟨F,(c _).mp h,fun _ g => a _ ((c _).mpr g)⟩

theorem saturate (Z : S.Models ZFC) (X R : S.Domain) :
    ∃ D, Saturated (S := S) X R D := by
  have zf' := ZFC.models_zf_l Z
  obtain ⟨F,h,a⟩ := supported_max Z X R
  obtainₛ D,t := ⟪r ∈ X | ∃ B ∈ F, rd_entry0_sat_l(B,r,R)⟫
  have sub : ∀ A, S.mem A F → S.MemberSubset A D :=
    fun _ m _ e => (t _).mpr ⟨(h.2 _ m).1 _ e,(h.2 _ m).2 _ e⟩
  obtain ⟨G,g⟩ := KP.exists_insert (ZF.modelsKP zf') F D
  have s : S.MemberSubset F G := fun _ m => (g _).mpr (.inl m)
  have v : Supported_d (S := S) X R G := by
    constructor
    · intro A m B n
      rcases (g _).mp m with e|rfl <;> rcases (g _).mp n with f|rfl
      · exact h.1 _ e _ f
      · exact .inl (sub _ e)
      · exact .inr (sub _ f)
      exact .inl (fun _ u => u)
    intro A m
    have z := (g _).mp m
    have e : S.MemberSubset A D :=
      z.elim (fun c => sub _ c) (fun d => by rw [d]; exact fun _ b => b)
    refine ⟨fun _ c => ((t _).mp (e _ c)).1,?_⟩
    intro r k
    obtain ⟨_,B,b,l⟩ := (t _).mp (e _ k)
    exact ⟨B,s _ b,l⟩
  have d := a _ v s _ ((g _).mpr (.inr rfl))
  refine ⟨D,fun _ m => ((t _).mp m).1,fun _ m u => (t _).mpr ⟨m,D,d,u⟩,?_⟩
  intro r q m n
  obtain ⟨_,A,b,l⟩ := (t _).mp m
  obtain ⟨_,B,c,u⟩ := (t _).mp n
  exact ⟨A,B,sub _ b,sub _ c,h.1 _ b _ c,l,u⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
