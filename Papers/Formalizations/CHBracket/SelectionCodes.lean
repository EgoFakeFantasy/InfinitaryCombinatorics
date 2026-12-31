import Formalizations.CHBracket.QuotientSquare
import Formalizations.CHBracket.TailOrder

/-!
# Countably many finite specifications

A specification records a neighborhood length, a set of input
histories and a graph assigning a finite output word to each input.
The two schedules are fixed for the whole construction.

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

set_predicate Code_d / selectionCode_m (s l X F) in S :=
  ⟪∃ r, kpair0_sat_l(r,X,F) ∧ kpair0_sat_l(s,l,r)⟫

set_predicate Short_d / selectionShort_m (n s) in S :=
  ⟪∃ l ∈ n, ∃ X F, Code_d(s,l,X,F) ∧ (∀ x ∈ X, x ⊆ n) ∧
    ∀ p ∈ F, ∃ x y, kpair0_sat_l(p,x,y) ∧ x ⊆ n ∧ y ⊆ n⟫

set_predicate FiniteCode_d / selectionFiniteCode_m (w s) in S :=
  ⟪∃ n ∈ w, Short_d(n,s)⟫

set_predicate Space_d / selectionSpace_m (w W) in S :=
  ⟪∀ s, s ∈ W ↔ FiniteCode_d(w,s)⟫

theorem code_unique (a : Code_d (S := S) s l X F) (b : Code_d (S := S) s n Y G) :
    l = n ∧ X = Y ∧ F = G := by
  obtain ⟨_,c,d⟩ := a
  obtain ⟨_,e,g⟩ := b
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ d g
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ c e
  exact ⟨rfl,rfl,rfl⟩

theorem code (Z : S.Models ZFC) (l X F : S.Domain) : ∃ s, Code_d (S := S) s l X F := by
  obtain ⟨a,b⟩ := (pairing Z).total X F
  obtain ⟨s,c⟩ := (pairing Z).total l a
  exact ⟨s,a,b,c⟩

structure CodeSpace (Z : S.Models ZFC) (n U X V Y T W : S.Domain) : Prop where
  words : S.IsPowerSetOf U n
  domains : S.IsPowerSetOf X U
  pairs : S.IsCartesianProduct (pairing Z) V U U
  graphs : S.IsPowerSetOf Y V
  data : S.IsCartesianProduct (pairing Z) T X Y
  product : S.IsCartesianProduct (pairing Z) W n T

theorem code_space (Z : S.Models ZFC) (n : S.Domain) :
    ∃ U X V Y T W, CodeSpace Z n U X V Y T W := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtainₛ U,u := ⟪𝒫(n)⟫
  obtainₛ X,x := ⟪𝒫(U)⟫
  obtain ⟨V,v⟩ := KP.kprod_exists_l kp' U U
  obtainₛ Y,y := ⟪𝒫(V)⟫
  obtain ⟨T,t⟩ := KP.kprod_exists_l kp' X Y
  obtain ⟨W,w'⟩ := KP.kprod_exists_l kp' n T
  exact ⟨U,X,V,Y,T,W,u,x,v,y,t,w'⟩

theorem CodeSpace.mem {Z : S.Models ZFC} (v : CodeSpace Z n U X V Y T W)
    (sub : S.MemberSubset m n) (a : Short_d (S := S) m s) : S.mem s W := by
  obtain ⟨l,hl,A,F,⟨r,e,d⟩,b,t⟩ := a
  have ax : S.mem A X := (v.domains _).mpr fun _ f =>
    (v.words _).mpr (fun _ g => sub _ (b _ f _ g))
  have fy : S.mem F Y := by
    apply (v.graphs _).mpr
    intro p hp
    obtain ⟨x,y,c,i,j⟩ := t _ hp
    exact (v.pairs _).mpr ⟨x,(v.words _).mpr (fun _ g => sub _ (i _ g)),y,
      (v.words _).mpr (fun _ g => sub _ (j _ g)),c⟩
  exact (v.product _).mpr ⟨l,sub _ hl,r,(v.data _).mpr ⟨A,ax,F,fy,e⟩,d⟩

theorem CodeSpace.finite {Z : S.Models ZFC} (v : CodeSpace Z n U X V Y T W)
    (hw : S.IsOmega w) (hn : S.mem n w) : Finite_d (pairing Z) w W := by
  have zf' := ZFC.models_zf_l Z
  let I := pairing Z
  have f : Finite_d I w n := ⟨n,hn,ZF.exists_inclusionInjection zf' _ (fun _ e => e)⟩
  have u := ZF.finite_power_l zf' I hw f v.words
  have x := ZF.finite_power_l zf' I hw u v.domains
  have y := ZF.finite_power_l zf' I hw (ZF.finite_product_l I zf' hw u u v.pairs) v.graphs
  exact ZF.finite_product_l I zf' hw f (ZF.finite_product_l I zf' hw x y v.data) v.product

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
