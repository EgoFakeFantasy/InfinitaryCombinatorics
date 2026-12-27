import Formalizations.CHBracket.MixedReadingTree

/-!
# Finite backward induction on internal depths

The last bad depth would have a good immediate successor. This uses
the maximum principle in the model, including at nonstandard depths.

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

theorem next_below (Z : S.Models ZFC) (ow : S.IsOrdinal w) (hl : S.mem l w)
    (hm : S.mem m w) (a : S.mem n l) (s : S.SuccessorOf m n) : m = l ∨ S.mem m l := by
  rcases ow.compare_eq_l Z.1 hm hl with e|h|h
  · exact .inl e
  · exact .inr h
  have irr := KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z)) l
  rcases succ_mem Z s h with v|rfl
  · exact (irr ((ow.mem hl).transitive _ a _ v)).elim
  exact (irr a).elim

theorem backward (Z : S.Models ZFC) (hw : S.IsOmega w) (hl : S.mem l w)
    (A : S.Domain → Prop) (sep : ∃ X, ∀ n, S.mem n X ↔ S.mem n l ∧ ¬ A n)
    (last : A l) (step : ∀ n m, S.mem n l → S.mem m w → S.SuccessorOf m n → A m → A n)
    (le : n = l ∨ S.mem n l) : A n := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  have ow := hw.isOrdinal kp'
  rcases le with rfl|a
  · exact last
  by_contra bad
  obtain ⟨X,b⟩ := sep
  have sub : S.MemberSubset X l := fun _ h => ((b _).mp h).1
  have fin := ZF.finite_subset_l (pairing Z) zf'
    ⟨l,hl,ZF.exists_inclusionInjection zf' _ (fun _ e => e)⟩ sub
  obtain ⟨i,t,top⟩ := ZF.finite_max_l (pairing Z) zf' hw (ow.mem hl) fin sub
    ⟨_,(b _).mpr ⟨a,bad⟩⟩
  obtain ⟨il,d⟩ := (b _).mp t
  obtain ⟨j,s,hj⟩ := hw.1.2 _ (ow.transitive _ hl _ il)
  apply d (step i j il hj s ?_)
  rcases next_below Z ow hl hj il s with rfl|jl
  · exact last
  by_contra no
  rcases top j ((b _).mpr ⟨jl,no⟩) with ji|rfl
  · exact KP.mem_irrefl_d kp' _ ((ow.mem hj).transitive _ s.predecessor_mem _ ji)
  exact KP.mem_irrefl_d kp' _ s.predecessor_mem

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
