import Formalizations.UniversalNull.PrincipalClass
import Formalizations.UniversalNull.QuotientRatings
import Formalizations.UniversalNull.CoupledQuotient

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
include Z in
theoremₛ coupled_rate (alg : Birth.Algebra_d pairs A R o)
    (cp : Coupled_d pairs G L o R A B w P) :
    ∃ Q K, Quotient_d M A R o B L G Q ∧ RatedOn_d pairs w Q R K ∧
      ∀ x r, ent x r P → M.mem x Q → ∃ s, ent x s K ∧ ValueEq_d M r s := by
  obtain_dep ⟨_,Q,U,V,C,S,z,f,g,_,quot,loc,_,res,reg,big,ff,graph,prob,quote⟩ := cp
  have sub x (hx : M.mem x Q) := ((quot _).mp hx).1
  have oq : Cond_order_d M Q V Q := by
    refine ⟨fun x hx => (res _ _).mpr ⟨hx,hx,alg.1 x (sub _ hx)⟩,?_,?_⟩
    · intro x y t hx hy ht xy yt
      exact (res _ _).mpr ⟨hx,ht,alg.2.1 x (sub _ hx) y (sub _ hy) t (sub _ ht)
        ((res _ _).mp xy).2.2 ((res _ _).mp yt).2.2⟩
    exact fun x _ bad => (proper Z ((res _ _).mp bad).2.1 rfl).elim
  obtain_dep ⟨K,rate,law⟩ := condition_rates Z oq reg big prob
  refine ⟨Q,K,quot,⟨V,res,oq,rate⟩,?_⟩
  intro x r xr hx
  obtain_dep ⟨X,_,xx⟩ := ff.2.2 _ (sub _ hx)
  have pr := principal_class Z alg loc res hx ((graph _ _).mp xx).2
  obtain_dep ⟨s,xs⟩ := rating_total Z oq rate hx
  exact ⟨s,xs,(quote _ _ xr).2 _ _ xx ((law _ _ _ pr).mp xs)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
