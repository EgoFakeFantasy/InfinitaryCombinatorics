import Formalizations.CHBracket.QuotientSquare
import Formalizations.CHBracket.ArrayAgreement

/-!
# Countable exclusions above each coordinate prefix

A record stores an index, a coordinate and a representative tail.
For one index and prefix at most one value at the coordinate is
excluded. All later parts of the representative are irrelevant.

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

set_predicate EqualAt_d / selectionEqualAt_m (K i x y) in S :=
  ⟪∀ r, rd_entry0_sat_l(r,i,K) → (r ∈ x ↔ r ∈ y)⟫

set_predicate Through_d / selectionThrough_m (K i x y) in S :=
  ⟪arrayAgree_sat_l(K,i,x,y) ∧ EqualAt_d(K,i,x,y)⟫

set_predicate Record_d / selectionRecord_m (p z i y) in S :=
  ⟪∃ a, kpair0_sat_l(a,z,i) ∧ kpair0_sat_l(p,a,y)⟫

set_predicate Forbid_d / selectionForbid_m (D z i y) in S :=
  ⟪∃ p ∈ D, Record_d(p,z,i,y)⟫

set_predicate Avoids_d / selectionAvoids_m (D K i x) in S :=
  ⟪∀ z y, Forbid_d(D,z,i,y) → ¬ Through_d(K,i,x,y)⟫

structure Exclusions (K α J D : S.Domain) : Prop where
  small : ∀ {z i y}, Forbid_d (S := S) D z i y →
    S.mem z J ∧ S.mem α i ∧ ∃ r, Rd_entry_d r i K
  unique : ∀ {z i x y}, Forbid_d (S := S) D z i x → Forbid_d (S := S) D z i y →
    Agree_d (S := S) K i x y → EqualAt_d (S := S) K i x y

theorem not_equal : ¬ EqualAt_d (S := S) K i x y ↔ Differ_d (S := S) K i x y := by
  constructor
  · intro h
    by_contra no
    exact h fun r e => by_contra fun b => no ⟨r,e,b⟩
  rintro ⟨r,e,t⟩ h
  exact t (h _ e)

theorem same_through (K i x : S.Domain) : Through_d (S := S) K i x x :=
  ⟨fun _ _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem through_symm (h : Through_d (S := S) K i x y) : Through_d (S := S) K i y x :=
  ⟨symmetric h.1,fun _ e => (h.2 _ e).symm⟩

theorem through_trans (h : Through_d (S := S) K i x y) (g : Through_d (S := S) K i y z) :
    Through_d (S := S) K i x z :=
  ⟨combine h.1 g.1,fun _ e => (h.2 _ e).trans (g.2 _ e)⟩

theorem through_earlier (o : S.IsOrdinal j) (ij : S.mem i j) (u : Agree_d (S := S) K j x y) :
    Through_d (S := S) K i x y := ⟨narrow o ij u,u _ ij⟩

theorem record_unique (a : Record_d (S := S) p z i y) (b : Record_d (S := S) p t j x) :
    z = t ∧ i = j ∧ y = x := by
  obtain ⟨_,m,n⟩ := a
  obtain ⟨_,g,h⟩ := b
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ n h
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ m g
  exact ⟨rfl,rfl,rfl⟩

theorem avoid_transfer (h : Avoids_d (S := S) D K i x) (t : Through_d (S := S) K i x y) :
    Avoids_d (S := S) D K i y := fun _ _ e v => h _ _ e (through_trans t v)

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
