import Formalizations.UniversalNull.CoupledQuotient
import Formalizations.UniversalNull.DenseRates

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

open Samples.Pricing Samples.Disintegration Samples.Mesh
variable (base : Birth.Algebra_d pairs A R o) (loc : Locus_d pairs A R o U Q)
    (res : Restricted_d M Q R V)

include base loc res in
theoremₛ principal_class (hx : M.mem x Q) (cl : Class_d M U Q x X) :
    Rpr_d Q V Q x X := by
  obtain_dep ⟨W,hw,xw⟩ := (loc.2 _).mp hx
  have xa := (loc.1 _ hw).1.1 _ xw
  refine ⟨class_open Z base loc res xa cl,(cl _).mpr ⟨hx,fun _ _ h => h⟩,?_⟩
  intro Y op xy p hp
  obtain ⟨pq,hit⟩ := (cl _).mp hp
  refine op.2.2 p pq (proper Z pq) ?_
  intro q qp
  obtain_dep ⟨T,ht,qt⟩ := (loc.2 _).mp qp.1
  obtain_dep ⟨V',hv,pv⟩ := (loc.2 _).mp pq
  have st := loc.1 _ ht
  have pt := st.2.1 _ qt _ ((loc.1 _ hv).1.1 _ pv) ((res _ _).mp qp.2.2).2.2
  obtain_dep ⟨r,rt,rq,rx⟩ := st.1.2.2.2 _ qt _ (hit _ ht pt)
  have hq := (loc.2 _).mpr ⟨T,ht,rt⟩
  exact ⟨r,⟨hq,proper Z hq,(res _ _).mpr ⟨hq,qp.1,rq⟩⟩,
    op.2.1 _ _ hx ⟨hq,proper Z hq,(res _ _).mpr ⟨hq,hx,rx⟩⟩ xy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
