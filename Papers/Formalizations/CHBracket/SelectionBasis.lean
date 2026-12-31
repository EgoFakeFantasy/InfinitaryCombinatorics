import Formalizations.CHBracket.QuotientSquare
import Formalizations.CHBracket.TailOrder

/-!
# A maximal filter base meeting every cone

The underlying points will be ordered pairs of first addresses.
We work with an internal directed family of subsets, subject to
meeting every prescribed cone. The union of a nonempty chain
still has this property.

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

set_predicate Dense_d / selectionDense_m (O R A) in S :=
  ⟪∀ c ∈ O, ∃ x ∈ A, rd_entry0_sat_l(c,x,R)⟫

set_predicate Basis_d / selectionBasis_m (X O R F) in S :=
  ⟪X ∈ F ∧ (∀ A ∈ F, A ⊆ X ∧ Dense_d(O,R,A)) ∧
    ∀ A ∈ F, ∀ B ∈ F, ∃ C ∈ F, C ⊆ A ∧ C ⊆ B⟫

structure Maximal (X O R F : S.Domain) : Prop where
  basis : Basis_d (S := S) X O R F
  full : ∀ A, Basis_d (S := S) X O R A → S.MemberSubset F A → S.MemberSubset A F

theorem start_basis (Z : S.Models ZFC) (d : Dense_d (S := S) O R X) :
    ∃ F, Basis_d (S := S) X O R F := by
  obtain ⟨F,f⟩ := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)) X X
  have m := (f _).mpr (.inl rfl)
  have u : ∀ A, S.mem A F → A = X := fun _ a => ((f _).mp a).elim id id
  refine ⟨F,m,?_,?_⟩
  · intro A a
    obtain rfl := u _ a
    exact ⟨fun _ h => h,d⟩
  intro A a B b
  have h := u _ a
  have k := u _ b
  rw [h,k]
  exact ⟨X,m,fun _ l => l,fun _ l => l⟩

theorem chain_union (Z : S.Models ZFC) (h : ∀ B, S.mem B A → Basis_d (S := S) X O R B)
    (c : Chain S A) (u : ∃ B, S.mem B A) :
    ∃ F, Basis_d (S := S) X O R F ∧ ∀ B, S.mem B A → S.MemberSubset B F := by
  have zf' := ZFC.models_zf_l Z
  obtainₛ F,t := ⟪⋃ A⟫
  obtain ⟨B,b⟩ := u
  have sub : ∀ G, S.mem G A → S.MemberSubset G F :=
    fun G g _ m => (t _).mpr ⟨G,g,m⟩
  refine ⟨F,⟨sub _ b _ (h B b).1,?_,?_⟩,sub⟩
  · intro C m
    obtain ⟨D,i,j⟩ := (t _).mp m
    exact (h _ i).2.1 _ j
  intro C m D n
  obtain ⟨G,g,r⟩ := (t _).mp m
  obtain ⟨H,l,s⟩ := (t _).mp n
  rcases c _ g _ l with a|a
  · obtain ⟨E,y,z⟩ := (h _ l).2.2 _ (a _ r) _ s
    exact ⟨E,sub _ l _ y,z⟩
  obtain ⟨E,y,z⟩ := (h _ g).2.2 _ r _ (a _ s)
  exact ⟨E,sub _ g _ y,z⟩

theorem maximal_basis (Z : S.Models ZFC) (d : Dense_d (S := S) O R X) :
    ∃ F, Maximal (S := S) X O R F := by
  have zf' := ZFC.models_zf_l Z
  obtainₛ U,v := ⟪𝒫(X)⟫
  obtainₛ W,w' := ⟪𝒫(U)⟫
  obtainₛ D,t := ⟪F ∈ W | selectionBasis_sat_l(X,O,R,F)⟫
  have b : ∀ F, S.mem F D ↔ Basis_d (S := S) X O R F := by
    intro F
    exact (t _).trans ⟨And.right,fun h =>
      ⟨(w' _).mpr fun _ m => (v _).mpr (h.2.1 _ m).1,h⟩⟩
  obtain ⟨F,f,l⟩ := Cuts.maximal Z D (by
    intro A a c
    by_cases o : ∃ B, S.mem B A
    · obtain ⟨G,g,e⟩ := chain_union Z (fun _ m => (b _).mp (a _ m)) c o
      exact ⟨G,(b _).mpr g,e⟩
    obtain ⟨G,g⟩ := start_basis Z d
    exact ⟨G,(b _).mpr g,fun _ m => (o ⟨_,m⟩).elim⟩)
  exact ⟨F,(b _).mp f,fun _ h => l _ ((b _).mpr h)⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
