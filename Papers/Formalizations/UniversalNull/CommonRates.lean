import Formalizations.UniversalNull.FiniteRates
import PredictionDense

/-! Use internal choice twice. First pick a finite set of prescriptions, then their representatives at one common stage. -/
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
variable (od : Cond_order_d M D V D)
    (unitG : ∀ x r, ent x r G → UnitReal_d pairs w r)
    (cap : ∀ E, fin E → M.MemberSubset E G → CapturedRates_d pairs w D V E)
    (fe : fin E) (needed : ∀ X, M.mem X E → ∃ x r, ent x r G ∧ Rpr_d D V D x X)

variable (M : Structure.{u}) in
set_predicate EventEntry_d / eventEntry_m (u X D V) bound in M :=
  ⟪∃ x r, kpair_sat_l(u,x,r) ∧ rpr_sat_l(D,V,D,x,X)⟫

variable (M : Structure.{u}) in
set_predicate PriceSource_d / priceSource_m (p X D V G H h) bound in M :=
  ⟪∃ x r s, entry_sat_l(p,x,h) ∧ rpr_sat_l(D,V,D,x,X) ∧ entry_sat_l(x,r,G) ∧
    entry_sat_l(p,s,H) ∧ valueEq_sat_l(r,s)⟫

include hw cap fe needed in
theoremₛ common_rates :
    ∃ C S H h j, Cond_order_d M C S C ∧ Rating_d pairs w C S H ∧ fn h C D ∧
      (∀ p q x y, ent p x h → ent q y h → ent p q S → ent x y V) ∧
      (∀ p q x y, ent p x h → ent q y h → Cmp_d M D V D x y → Cmp_d M C S C p q) ∧
      fn j E C ∧ ∀ X p, ent X p j → PriceSource_d M p X D V G H h := by
  let ρ := ((Definable.nilEnv w).push V).push D
  let φ : BinarySchema 2 := {code := closedₛ[eventEntry_m_freeClosed] eventEntry_m}
  have read X u : φ.denote ρ X u ↔ EventEntry_d M u X D V :=
    readₛ eventEntry_sat_l M Z.1 zf ((ρ.push X).push u)
  obtain_dep ⟨l,fl,get⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := E) (Y := G) (by
    intro X hx
    obtain_dep ⟨x,r,⟨u,key,ug⟩,ax⟩ := needed _ hx
    exact ⟨u,ug,(read _ _).mpr ⟨x,r,key,ax⟩⟩)
  obtain_dep ⟨T,tg,ft,hit⟩ := Guardrail.Prediction.finite_range Z hw fe fl
  obtain_dep ⟨C,S,H,h,oc,rate,fh,mon,cmp,src⟩ := cap _ ft tg
  let σ := (((((Definable.nilEnv w).push h).push H).push G).push V).push D
  let ψ : BinarySchema 5 := {code := closedₛ[priceSource_m_freeClosed] priceSource_m}
  have choose X p : ψ.denote σ X p ↔ PriceSource_d M p X D V G H h :=
    readₛ priceSource_sat_l M Z.1 zf ((σ.push X).push p)
  obtain_dep ⟨j,fj,look⟩ := ZFC.uniformize_formula_l pairs Z ψ σ (X := E) (Y := C) (by
    intro X hx
    obtain_dep ⟨u,ug,xu⟩ := fl.2.2 _ hx
    obtain_dep ⟨x,r,key,ax⟩ := (read _ _).mp (get _ _ xu)
    obtain_dep ⟨p,s,px,ps,eq⟩ := src x r ⟨u,key,hit _ _ xu⟩
    exact ⟨p,fh.input_mem_of_pairMember px,
      (choose _ _).mpr ⟨x,r,s,px,ax,⟨u,key,ug⟩,ps,eq⟩⟩)
  exact ⟨C,S,H,h,j,oc,rate,fh,mon,cmp,fj,fun _ _ xp => (choose _ _).mp (look _ _ xp)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
