import Formalizations.UniversalNull.TupleMove
import Formalizations.UniversalNull.SampleInvariant

/-! Invariance of the entire Boolean image of the label product. -/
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
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)
variable (labels : Cond_order_d M K L K) (ha : M.mem a K) (great : ∀ t, M.mem t K → ent t a L)
    (rows : RowPower_d pairs E K L D V)
variable (sys : System_d pairs w P X K L a B R)
variable (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S) (dst : Cond_order_d M C S C)
    (ck : Check_d M b w Q)
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {D₀ V₀ K₁ L₁ F₁ q₁ t₁ f₀ Z₁ ε τ ω : M.Domain}
    (reg : Forest.Regular_d M C S D₀ V₀ z)
    (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (table : TupleTable_d pairs w P E J D L B R b A Q C I)
    (img : SampleImage_d zf D V ε C S c K₁ L₁ D₀ V₀ z I F₁ q₁ t₁ f₀ Z₁)
    (single : UnaryBook_d pairs w P F π) (many : TensorBook_d pairs w P E J F π τ)
    (group : JointAction_d pairs w P X τ B R b A T C D₀ V₀ F G ψ)
    (action : Action_d pairs D₀ V₀ G U)

include hw py index ord top names pool step dst ck enum onto reg hc high table img single many group action in
theoremₛ tuple_invariant : M.MemberSubset Z₁ U := by
  refine invariant_table Z enum onto ord top names pool step dst reg group hc high img action
    (fun p x h => ((table p x).mp h).1) ?_
  intro f g h d H reord fix fh cf named x y xy p
  obtain_dep ⟨l,fl,ten⟩ := many.2 f h fh
  obtain_dep ⟨_,r,one⟩ := single.1.2.1 f l fl
  obtain_dep ⟨_,v,all⟩ := many.1.2.1 f h fh
  rw [table p x,table p y]
  refine and_congr Iff.rfl (and_congr (iff_of_true xy.1 xy.2.1) ?_)
  exact matched_rectangles Z enum onto hw py ord top names step reord fix all.1 cf named ck xy
    (fun q Y => TupleTags_d pairs w P E J L q Y p)
    (fun {_ _ _ _} idx cl pre => move_tuple_tags Z hw py index (single.2 f l fl)
      one.1 ten all.1 idx cl pre)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
