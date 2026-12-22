import Formalizations.UniversalNull.AdjointSection
import Formalizations.UniversalNull.FactorBridge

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    {Ξ : M.Domain → Prop} (gg : Generic_d M C S C Ξ)
local_alias "atD" => extension_l M zf D V D
local_alias "atC" => extension_l M zf C S C
variable (sec : Section_d pairs C S D V f L)
local_alias "Ω₀" => projected M D V f Ξ
local_alias "smallExt" => atD (projected M D V f Ξ)
local_alias "largeExt" => atC Ξ

include od oc pr hb top gg sec in
theoremₛ section_extension (gc : Ξ c) (e : M.Domain → (largeExt).Domain)
    (ce : ∀ x t, Check_d M c x t → Qval_d M C S C Ξ t (e x)) :
    ∃ j : M.Domain → (smallExt).Domain,
      (∀ x t, Check_d M b x t → Qval_d M D V D Ω₀ t (j x)) ∧
      Function.Injective j ∧ (∀ x v, (smallExt).mem v (j x) ↔ ∃ y, M.mem y x ∧ j y = v) ∧
      ∃ m : (smallExt).Domain → (largeExt).Domain, Function.Injective m ∧
        (∀ x u, (largeExt).mem u (m x) ↔ ∃ a, (smallExt).mem a x ∧ m a = u) ∧
        (∀ x, m (j x) = e x) ∧
        ∀ a s t, Qval_d M D V D Ω₀ s a → Nmap_d M L s t → Qval_d M C S C Ξ t (m a) := by
  have gs := project_generic Z od pr gg
  obtain_dep ⟨i,gi⟩ := gs.inhabited
  have gb := gs.upward _ _ gi hb (top _ (gs.proper _ gi).1)
  obtain_dep ⟨j,cj,all,ji⟩ := check_map_l od zf gs gb
  have eq := section_pull Z od sec gg
  have hit : Pull_generic_d M L Ξ b := eq.symm ▸ gb
  have ext := stage_extension_l od oc zf (section_regular Z od pr sec) gg ⟨b,hit⟩
  rw [eq] at ext
  obtain_dep ⟨m,vals,full,mi⟩ := ext
  refine ⟨j,cj,ji,all,m,mi,full,?_,vals⟩
  intro x
  obtain_dep ⟨d,bd,gd⟩ := hit
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb x
  obtain_dep ⟨t,ct,_⟩ := zf_check_l M zf (gg.proper d gd).1 x
  have one y : ent b y L ↔ y = d := ⟨fun by' => sec.1.1.2 _ _ _ by' bd,fun h => h.symm ▸ bd⟩
  exact qval_unique_l (vals _ _ _ (cj _ _ cs) (nmap_check_l zf one cs ct))
    (check_map_change_l oc zf gg gc gd e ce _ _ ct)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
