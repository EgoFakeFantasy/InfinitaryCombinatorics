import Formalizations.UniversalNull.TestReplay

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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen
open RandomInput
local_alias "Ext" => extension_l M zf B R B
variable {G' : (target).Domain} (gs : ∀ y, (target).mem y G' ↔ ∃ p, Ω p ∧ ι p = y)

def Installs (B R D S b H w T j c : M.Domain) (ord : Cond_order_d M B R B) : Prop :=
  ∀ d, M.mem d D → ∃ e δ f, M.mem e D ∧ ent e d S ∧ M.mem δ c ∧
    SamplerName Z B R b e f w ord ∧ Replay Z pairs B R D S b e H δ f w T j

include py prep gen gb chk gs in
theoremₛ sampler_density (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (top : ∀ p, M.mem p B → ent p b R) (bk : Book_d M w P T)
    (install : Installs Z B R D S b H w T j c prep.sys.order) :
    FoundSampler_d (pairing ez) G' (ι H) (ι c) (ι T) (ι j) (ι w) := by
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨p,gp,keep⟩ := no_sampler Z prep.sys.order gen gb ι chk gs no
  have hp := gen.proper _ gp
  obtain_dep ⟨d,hd,pd⟩ := prep.sys.located p hp.1 hp.2
  obtain_dep ⟨e,δ,f,he,ed,dc,chart,replay⟩ := install d hd
  obtain_dep ⟨q,qe,qp⟩ := prep.sys.lift e d he hd ed p pd
  have hq := prep.sys.inside e he q qe
  obtain_dep ⟨Γ,γ,gq⟩ := internal_generic_l prep.sys.order enum onto hq.1 hq.2
  have bt := γ.upward q b gq (gen.proper _ gb).1 (top _ hq.1)
  obtain_dep ⟨u,check,all,one⟩ := check_map_l prep.sys.order zf γ bt
  obtain_dep ⟨G,gs',_⟩ := Generic_d.value_set_l zf prep.sys.order γ u
    (fun x => (gval_check_map_l prep.sys.order zf γ bt u check x (u x)).mpr rfl)
  exact keep Γ γ (γ.upward q p gq hp.1 qp) u check G gs'
    (replay_sampler Z py prep γ bt u check all one gs' bk he ⟨q,qe,gq⟩ dc chart replay)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
