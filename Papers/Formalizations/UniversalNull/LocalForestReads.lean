import Formalizations.UniversalNull.ForestStage
import Formalizations.UniversalNull.FibreRows

/-! Read the forest over a single projection, before constructing a preparation or a pair of petals. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest RandomInput Insertion
variable (ord : Cond_order_d M v L v) (step : Two_step_d M v L v d A T U C K)
    (dst : Cond_order_d M C K C) (nt : Name_d M v T)

    (dense : Dmap_d C K C e J e W) (oe : Cond_order_d M e J e)
    (pre : Forces_d M v L v (preord_m (.bound 0) (.bound 1)) (ord_env_l M A T) d)
    (mark : MarkRelation_d M v L d k P s C W e J μ)
    {Δ : M.Domain → Prop} (gen : Generic_d M e J e Δ)
local_alias "pulled" => Pull_generic_d M W Δ
local_alias "first" => First_generic_d M v L pulled
local_alias "Base" => extension_l M zf v L v first
local_alias "Stage" => extension_l M zf e J e Δ
local_alias "second" => Second_generic_d M zf v L v first pulled
variable (values : ForestValues Z w s G R b v L d A T t₀ ord)
    (nh : Name_d M v t₀) (hk : M.mem k w)
    (os : Cond_order_d M s R s) (pr : Projection_d pairs s R v L G)

include hw py ord step dst nt dense oe pre values nh os pr in
theoremₛ local_forest_reads (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (na : Name_d M v A) (high : ∀ p, M.mem p v → ent p d L) :
    StageReads M w P s R v L d C W e J := by
  intro k hk μ mark
  refine ⟨fun _ h => constant_label Z hw py ord step dst nt dense oe mark values nh hk enum onto
    na high pr.1 h,?_⟩
  intro Δ gen
  have law {E} (ed : DenseLabels_d M s R E) :=
    front_of_acceptance Z hw py ord step dst nt dense oe pre mark gen values nh hk os
      (fun _ bg => live_dense Z os pr bg) ed
  exact ⟨fun _ ed => (law ed).1,(law (E := s) (fun _ h => ⟨_,h,h,os.refl _ h⟩)).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
