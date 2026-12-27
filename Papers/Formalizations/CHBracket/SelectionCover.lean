import Formalizations.CHBracket.SelectionLists

/-!
# A countable cover by classes of compatible parameters

A class has a fixed cone and a fixed color. The cone can subsequently
be shrunk and a single point chosen for all parameters in any internal
finite subfamily of the class.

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

set_predicate Class_d / selectionClass_m (R F H z y) in S :=
  ⟪∃ o a, kpair0_sat_l(z,o,a) ∧ selectionGood_sat_l(R,F,H,o,a,y)⟫

structure Classes (O Y d J G : S.Domain) : Prop where
  cover : ∀ y, S.mem y Y → ∃ z, S.mem z J ∧ Rd_entry_d z y G
  valid : ∀ z y, Rd_entry_d z y G → S.mem z J ∧ S.mem y Y
  pair : ∀ z, S.mem z J → ∃ o, S.mem o O ∧ ∃ a, S.mem a d ∧ KPair_d S z o a

structure Uniform (Z : S.Models ZFC) (w X O R H Y d J G : S.Domain) : Prop extends
    Classes (S := S) O Y d J G where
  small : S.CardinalLessOrEqual (pairing Z) J w
  common : ∀ {z o a D c}, S.mem z J → KPair_d S z o a → Finite_d (pairing Z) w D →
    (∀ y, S.mem y D → Rd_entry_d z y G) → S.mem c O → Subcone_d (S := S) X R o c →
      ∃ x, S.mem x X ∧ Rd_entry_d c x R ∧ ∀ y, S.mem y D → Pool.Triple_d (S := S) H y x a

theorem cover (Z : S.Models ZFC) (hw : S.IsOmega w) (b : Cones (S := S) X O R)
    (sz : S.CardinalLessOrEqual (pairing Z) O w) (fin : Finite_d (pairing Z) w d)
    (total : ∀ y, S.mem y Y → ∀ x, S.mem x X → ∃ a, S.mem a d ∧ Pool.Triple_d (S := S) H y x a) :
    ∃ J G, Uniform Z w X O R H Y d J G := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtain ⟨F,h⟩ := maximal_basis Z b.dense
  obtain ⟨J,l⟩ := KP.kprod_exists_l kp' O d
  have small := ZF.countable_product_l (pairing Z) zf' hw sz
    (ZF.finite_countable_l (pairing Z) zf' hw fin) l
  obtain ⟨B,t⟩ := KP.kprod_exists_l kp' J Y
  obtainₛ G,g := ⟪u ∈ B | ∃ z y, kpair0_sat_l(u,z,y) ∧ selectionClass_sat_l(R,F,H,z,y)⟫
  have v : Table J Y G (Class_d (S := S) R F H) := cut_table kp' t g
  refine ⟨J,G,⟨⟨?_,fun _ _ e => ⟨((v.2 _ _).mp e).1,((v.2 _ _).mp e).2.1⟩,
    fun _ m => (l _).mp m⟩,small,?_⟩⟩
  · intro y m
    obtain ⟨o,e,a,j,k⟩ := h.one Z hw b fin (total _ m)
    obtain ⟨z,c⟩ := (pairing Z).total o a
    have r := (l _).mpr ⟨_,e,_,j,c⟩
    exact ⟨z,r,(v.2 _ _).mpr ⟨r,m,o,a,c,k⟩⟩
  intro z o a D c _ p f k mc s
  refine h.simultaneous Z hw f ?_ mc s
  intro y m
  obtain ⟨_,_,_,_,p',r⟩ := (v.2 _ _).mp (k _ m)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ p p'
  exact r

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
