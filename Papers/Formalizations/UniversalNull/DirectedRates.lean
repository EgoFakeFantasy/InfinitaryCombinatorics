import Formalizations.UniversalNull.FiniteRequirements
import Formalizations.UniversalNull.FiniteRates

/-! Finite capture works for internally directed families even if different stages recode the same real. -/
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
open Birth Samples.Mesh

section
variable (M : Structure.{u})
set_predicate Continues_d / continues_m (E H) in M :=
  ⟪∀ x r, entry_sat_l(x,r,E) → ∃ s, entry_sat_l(x,s,H) ∧ valueEq_sat_l(r,s)⟫
set_predicate InOneTable_d / inOneTable_m (I E) in M :=
  ⟪∃ H ∈ I, Continues_d(E,H)⟫
end

variable (realH : ∀ H, M.mem H I → ∀ x r, ent x r H → UnitReal_d pairs w r)
    (ne : ∃ H, M.mem H I)
    (dir : ∀ H K, M.mem H I → M.mem K I → ∃ L, M.mem L I ∧ Continues_d M H L ∧ Continues_d M K L)
    (un : ∀ x, M.mem x G ↔ ∃ H, M.mem H I ∧ M.mem x H)

include realH un in
theoremₛ real_union (xr : ent x r G) : UnitReal_d pairs w r := by
  obtain_dep ⟨u,key,ug⟩ := xr
  obtain_dep ⟨H,hi,uh⟩ := (un _).mp ug
  exact realH _ hi _ _ ⟨u,key,uh⟩

include hw realH ne dir un in
theoremₛ common_table (fe : fin E) (eg : M.MemberSubset E G) : InOneTable_d M I E := by
  obtainₛ P,pow := ⟪𝒫(E)⟫
  obtainₛ A,cut := ⟪K ∈ P | inOneTable_sat_l(I,K)⟫
  apply finite_requirements Z hw fe pow cut
  · intro K empty
    obtain_dep ⟨H,hi⟩ := ne
    exact ⟨H,hi,fun _ _ h => h.elim fun _ v => (empty _ v.2).elim⟩
  intro K i T ke ie ih ins
  obtain_dep ⟨H,hi,prev⟩ := ih
  obtain_dep ⟨J,ji,ij⟩ := (un _).mp (eg _ ie)
  obtain_dep ⟨L,li,hl,jl⟩ := dir _ _ hi ji
  refine ⟨L,li,?_⟩
  rintro x r ⟨u,key,ut⟩
  rcases (ins _).mp ut with uk | rfl
  · obtain_dep ⟨s,xs,rs⟩ := prev x r ⟨u,key,uk⟩
    obtain_dep ⟨t,xt,st⟩ := hl _ _ xs
    have hr := real_union Z realH un (x := x) (r := r) ⟨u,key,eg _ (ke _ uk)⟩
    exact ⟨t,xt,value_agreement Z hr (realH _ hi _ _ xs) (realH _ li _ _ xt) rs st hw⟩
  exact jl x r ⟨_,key,ij⟩

include hw realH ne dir un in
theoremₛ capture_union (prices : ∀ H, M.mem H I → CapturedRates_d pairs w D V H)
    (fe : fin E) (eg : M.MemberSubset E G) : CapturedRates_d pairs w D V E := by
  obtain_dep ⟨J,ji,matchJ⟩ := common_table Z hw realH ne dir un fe eg
  obtain_dep ⟨C,S,H,h,oc,rate,fh,mon,cmp,hit⟩ := prices _ ji
  refine ⟨C,S,H,h,oc,rate,fh,mon,cmp,?_⟩
  intro x r xr
  obtain_dep ⟨s,xs,rs⟩ := matchJ _ _ xr
  obtain_dep ⟨p,t,px,pt,st⟩ := hit _ _ xs
  obtain_dep ⟨u,key,ue⟩ := xr
  have hr := real_union Z realH un (x := x) (r := r) ⟨u,key,eg _ ue⟩
  exact ⟨p,t,px,pt,value_agreement Z hr (realH _ ji _ _ xs) (rating_real Z rate pt) rs st hw⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
