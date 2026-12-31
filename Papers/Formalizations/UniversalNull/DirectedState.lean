import Formalizations.UniversalNull.DirectedRates
import Formalizations.UniversalNull.PasteRates

/-! One charge on the completion from a directed family of coherently priced dense fragments. -/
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

include hw in
theoremₛ directed_state (od : Cond_order_d M D V D)
    (realH : ∀ H, M.mem H I → ∀ x r, ent x r H → UnitReal_d pairs w r)
    (ne : ∃ H, M.mem H I)
    (dir : ∀ H K, M.mem H I → M.mem K I → ∃ L, M.mem L I ∧ Continues_d M H L ∧ Continues_d M K L)
    (prices : ∀ H, M.mem H I → CapturedRates_d pairs w D V H)
    (dense : ∀ y, M.mem y D → ∃ H, M.mem H I ∧ ∃ x r, ent x r H ∧ ent x y V) :
    ∃ K, Rating_d pairs w D V K ∧ ∀ H, M.mem H I → Continues_d M H K := by
  obtainₛ G,un := ⟪⋃I⟫
  have raw H (hi : M.mem H I) x r (xr : ent x r H) : ent x r G := by
    obtain_dep ⟨u,key,uh⟩ := xr
    exact ⟨u,key,(un _).mpr ⟨H,hi,uh⟩⟩
  obtain_dep ⟨K,rate,eq⟩ := paste_rates Z hw od (fun _ _ => real_union Z realH un)
    (fun _ => capture_union Z hw realH ne dir un prices) (by
      intro y hy
      obtain_dep ⟨H,hi,x,r,xr,xy⟩ := dense _ hy
      exact ⟨x,r,raw _ hi _ _ xr,xy⟩)
  refine ⟨K,rate,?_⟩
  intro H hi x r xr
  have hit := raw _ hi _ _ xr
  have hx := (captured_positive Z hw (fun _ _ => real_union Z realH un)
    (fun _ => capture_union Z hw realH ne dir un prices) hit).1
  obtain_dep ⟨s,xs⟩ := rating_total Z od rate hx
  exact ⟨s,xs,eq _ _ _ hit xs⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate DirectedState_d / directedState_m () bound in M using I₀ :=
  ⟪∀ w D V I, Formula.satisfies_isOmega_iff(w) → cond_order_sat_l(D,V,D) →
    (∀ H ∈ I, ∀ x r, entry_sat_l(x,r,H) → unitReal_sat_l(w,r)) → (∃ H, H ∈ I) →
    (∀ H K, H ∈ I → K ∈ I → ∃ L ∈ I, continues_sat_l(H,L) ∧ continues_sat_l(K,L)) →
    (∀ H ∈ I, capturedRates_sat_l(w,D,V,H)) →
    (∀ y ∈ D, ∃ H ∈ I, ∃ x r, entry_sat_l(x,r,H) ∧ entry_sat_l(x,y,V)) →
    ∃ K, rating_sat_l(w,D,V,K) ∧ ∀ H ∈ I, continues_sat_l(H,K)⟫

def directedState : Sentence := ⟨directedState_m,directedState_m_freeClosed⟩

theoremₛ derives_directedState : Derives ZFC directedState := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  intro f
  apply (directedState_sat_l I₀ z.1 (ZFC.models_zf_l z) (⟨Fin.elim0,f⟩ : Env N 0)).mpr
  intro w D V I hw od realH ne dir prices dense
  exact directed_state z hw od realH ne dir prices dense

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
