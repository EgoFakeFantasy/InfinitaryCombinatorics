import Formalizations.UniversalNull.PrincipalSample
import Formalizations.UniversalNull.SampleDensity
import Formalizations.UniversalNull.UnaryDiagonal
import Formalizations.UniversalNull.ProductFixed

/-! The exact fixed algebra, for the full random factor over the forest.
No separability, countability or chain condition is required of the label order. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fixed : ∀ f g, Reorders_d M w P B R f g → ent b b g)
    (fam : Family_d pairs w P X F) (book : SpatialBook_d pairs w P F π)
    (labels : Cond_order_d M K L K) (great : ∀ p, M.mem p K → ent p a L)
    (tapes : UnaryBook_d pairs w P F π)
    (group : JointAction_d pairs w P X π B R b A T C D V F G ψ)
variable {K₁ L₁ F₁ q₁ t₁ f₀ Z₁ : M.Domain}
    (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (ck : Check_d M b w k)
    (table : LabelTable_d pairs w P K L B R b A k C I)
    (img : SampleImage_d zf K L a C S c K₁ L₁ D V z I F₁ q₁ t₁ f₀ Z₁)
    (action : Action_d pairs D V G U)

include Z enum onto hw py sys ord top names pool step big reg fam labels great tapes group
  hc high ck table img action in
theoremₛ joint_fixed (ha : M.mem a K) (alg : BooleanZF.Cba_d pairs D V z)
    (small : Forest.Regular_d M K L K₁ L₁ z) : U = Z₁ := by
  have sub := sample_invariant Z enum onto hw py ord top names pool step big reg group hc high
    ck table img tapes action
  have old : Compression.Old_d pairs D V z Z₁ := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,old⟩ := img
    exact old
  apply Birth.dense_fixed Z alg action old sub
  intro Y hy nz
  obtain ⟨yd,inv⟩ := (action.2.2.2.2 Y).mp hy
  obtain_dep ⟨d,_,E,de,ne,ey⟩ := sample_density Z enum onto hw py sys ord top names pool step
    big reg fam labels great tapes group inv ck table img.1 img.2.1 img.2.2.1 yd nz
  have member := principal_sample Z enum onto labels ha great big hc high reg alg small
    (fun p x h => ((table p x).mp h).1) img de
  exact ⟨E,member,ne,ey⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
