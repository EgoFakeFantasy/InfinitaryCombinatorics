import Formalizations.UniversalNull.PatchProbability
import Formalizations.UniversalNull.DenseRates

/-! Coincident principal opens in the target already coincide in every common source. Use reflection of compatibility for each strengthening. -/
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
open Forest Insertion Samples
open Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh
variable (oc : Cond_order_d M C S C) (od : Cond_order_d M D V D)
    (fh : fn h C D)
    (mon : ∀ p q x y, ent p x h → ent q y h → ent p q S → ent x y V)
    (cmp : ∀ p q x y, ent p x h → ent q y h → Cmp_d M D V D x y → Cmp_d M C S C p q)

include Z od fh mon cmp in
theoremₛ event_mem (px : ent p x h) (qy : ent q y h)
    (ax : Rpr_d D V D x X) (ay : Rpr_d D V D y X) (op : Ropen_d C S C Y)
    (qy' : M.mem q Y) : M.mem p Y := by
  have hp := fh.input_mem_of_pairMember px
  apply op.2.2 _ hp (proper Z hp)
  intro u up
  obtain_dep ⟨v,hv,uv⟩ := fh.2.2 _ up.1
  obtain_dep ⟨z,zv,zy⟩ := ay.dense_l zf od ax.2.1 v ⟨hv,proper Z hv,mon _ _ _ _ uv px up.2.2⟩
  obtain_dep ⟨r,ru,rq⟩ := cmp _ _ _ _ uv qy ⟨z,zv,zy⟩
  exact ⟨r,ru,op.2.1 _ _ (fh.input_mem_of_pairMember qy) ⟨ru.1,ru.2.1,rq⟩ qy'⟩

include Z od fh mon cmp in
theoremₛ reflect_event (px : ent p x h) (qy : ent q y h)
    (ax : Rpr_d D V D x X) (ay : Rpr_d D V D y X) (bq : Rpr_d C S C q Y) :
    Rpr_d C S C p Y :=
  ⟨bq.1,event_mem Z od fh mon cmp px qy ax ay bq.1 bq.2.1,
   fun _ ww pw => bq.2.2 _ ww (event_mem Z od fh mon cmp qy px ay ax ww pw)⟩

include od fh mon cmp in
theoremₛ equal_rates (rate : Rating_d pairs w C S H)
    (px : ent p x h) (qy : ent q y h) (ax : Rpr_d D V D x X) (ay : Rpr_d D V D y X)
    (pr : ent p r H) (qs : ent q s H) : r = s := by
  obtain_dep ⟨_,_,_,_,_,_,pf,law⟩ := rate
  obtain_dep ⟨_,Y,bq,ys⟩ := (law _ _).mp qs
  have py := reflect_event Z od fh mon cmp px qy ax ay bq
  obtain_dep ⟨_,_,ff⟩ := pf.1
  exact ff.1.2 _ _ _ ((rate_at Z law py _).mp pr) ys

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
