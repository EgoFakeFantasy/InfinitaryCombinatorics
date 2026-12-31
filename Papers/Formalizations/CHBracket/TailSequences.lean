import Formalizations.CHBracket.TailComposition
import Formalizations.CHBracket.GradePatch
import Formalizations.CHBracket.StageDemand

/-!
# Fusion for sequences internal to the extension

A fixed finite budget is preserved in the original order. Eventual
stabilization at each grade only needs to hold modulo the root.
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

namespace TailSystem
variable (τ : TailSystem π)

def Stays (g₀ : Grades π w) (F i m n p : S.Domain) :=
  ∀ j, S.mem j w → S.mem n j → ∀ q, Rd_entry_d j q F → τ.Keep g₀ i m p q

structure Sequence (g₀ : Grades π w) (F : S.Domain) : Prop where
  fn : S.IsSetFunctionFromTo (pairing π.z) F w τ.Q
  descends : ∀ n j p q, S.mem n j → Rd_entry_d n p F → Rd_entry_d j q F → τ.Le q p
  stable : ∀ i, g₀.Active i → ¬ S.mem i τ.α → ∀ m, S.mem m w →
    ∃ n p, Rd_entry_d n p F ∧ τ.Stays g₀ F i m n p

def Fusion (g₀ : Grades π w) :=
  ∀ F, τ.Sequence g₀ F → ∀ n p, Rd_entry_d n p F →
    ∀ C, g₀.Budget C → g₀.BackOf τ.α C →
    (∀ i, g₀.Active i → ∀ m, S.mem m w → Rd_entry_d i m C → τ.Stays g₀ F i m n p) →
      ∃ r, S.mem r τ.Q ∧ g₀.Save C p r ∧ ∀ j q, Rd_entry_d j q F → τ.Le r q

theorem eventually (hw : S.IsOmega w) (iv : g₀.Intervals)
    (d : τ.Sequence g₀ F) (ei : g₀.Active i) (ia : ¬ S.mem i τ.α) (hm : S.mem m w)
    (u : Rd_entry_d n p F) (k' : τ.Stays g₀ F i m n p)
    (nj : ¬ S.mem j n) (jl : S.mem j l) (v : Rd_entry_d j q F) (y : Rd_entry_d l r F) :
    τ.Keep g₀ i m q r := by
  have hn := d.fn.input_mem_of_pairMember u
  have hj := d.fn.input_mem_of_pairMember v
  have hl := d.fn.input_mem_of_pairMember y
  have ow := hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))
  rcases ow.compare_eq_l π.z.1 hn hj with rfl|a|a
  · obtain rfl := d.fn.1.2 _ _ _ u v
    exact k' _ hl jl _ y
  · exact τ.keep_interval iv ei ia hm (d.fn.output_mem_of_pairMember u)
      (d.fn.output_mem_of_pairMember v) (d.descends _ _ _ _ a u v) (d.descends _ _ _ _ jl v y)
      (k' _ hl ((ow.mem hl).transitive _ jl _ a) _ y)
  exact (nj a).elim

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
