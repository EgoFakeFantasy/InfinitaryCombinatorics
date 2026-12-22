import Formalizations.UniversalNull.LowerReadings
import Formalizations.UniversalNull.FastDominating

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
variable {M : Structure.{1}} (Z : M.Models ZFC)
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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen
open InfinitaryCombinatorics.Forcing.Boolean
open InfinitaryCombinatorics.CountableSupport.Values

section
variable (M : Structure.{u})
set_predicate Prefix_d / prefix_m (D R S h f α X) in M :=
  ⟪X ⊆ f ∧ ∀ u ∈ D, entry_sat_l(f,u,S) → ∀ r ∈ α, entry_sat_l(u,r,h) →
    lowerCopy_sat_l(f,R,u,X)⟫
set_predicate ArbitraryHigh_d / arbitraryHigh_m (w c D R S h) in M :=
  ⟪∀ d ∈ D, ∀ α ∈ c, ∃ e C, e ∈ D ∧ entry_sat_l(e,d,S) ∧ total_sat_l(w,e,R,C) ∧
    ∀ f ∈ D, entry_sat_l(f,e,S) →
      ∃ X, Prefix_d(D,R,S,h,f,α,X) ∧ fast_sat_l(w,f,e,X,R,C)⟫
end

theoremₛ fast_marks (reg : M.IsRegularCardinal pairs c) (kc : M.mem k c)
    (height : fn h D c) (high : ArbitraryHigh_d M w c D R S h) :
    FastMarks_d pairs w k D R S := by
  intro K sub small d hd
  obtain_dep ⟨α,ha,low⟩ := common_height Z reg kc height sub small
  obtain_dep ⟨e,C,he,ed,tot,all⟩ := high d hd α ha
  refine ⟨e,C,he,ed,tot,?_⟩
  intro u hu f hf fe fu
  obtain_dep ⟨r,_,ur⟩ := height.2.2 u (sub u hu)
  obtain_dep ⟨X,⟨_,pre⟩,fast⟩ := all f hf fe
  exact lower_fast Z (pre u (sub u hu) fu r (low u hu r ur) ur) fast

include prep gen gb chk full inj in
theoremₛ dominates_high (ik : M.IsInfiniteCardinal pairs w k) (sc : M.IsCardinalSuccessor pairs c k)
    (cc : Ccc_d M pairs k B R B) (height : fn h D c)
    (high : ArbitraryHigh_d M w c D R S h) : BelowDom_d (pairing ez) (ι w) (ι k) := by
  have reg := ZFC.cardinal_succ_regular_l pairs Z prep.omega ik sc
  exact below_dominating Z prep gen gb ι chk full inj ik cc
    (fast_marks Z reg sc.2.1 height high)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
