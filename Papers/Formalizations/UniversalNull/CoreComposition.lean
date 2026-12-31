import Formalizations.UniversalNull.CorePath
import Formalizations.UniversalNull.LargerRates
import Formalizations.UniversalNull.CorePrice
import Formalizations.UniversalNull.ChargeOrder

/-! Composition of the regular open images follows from inclusion and equality of the three cell probabilities. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
open Samples Samples.Mesh Samples.Pricing Samples.Average Birth
open RandomInput
variable {N₂ : Structure.{u}} (Z₂ : N₂.Models ZFC) (j : N₁.Domain → N₂.Domain)
    (ji : Function.Injective j) (jf : ∀ a y, N₂.mem y (j a) ↔ ∃ x, N₁.mem x a ∧ j x = y)
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "comp" => fun x => j (ι x)
variable {P' D' V' B' S' z' g' K' a' : N₁.Domain}
    {P₂ D₂ V₂ B₂ S₂ z₂ g₂ a₂ c₂ : N₂.Domain}
    (nat : N₁.IsOmega (ι w)) (py' : N₁.IsPowerSetOf P' (ι w))
    (nat₂ : N₂.IsOmega (j (ι w))) (py₂ : N₂.IsPowerSetOf P₂ (j (ι w)))
    (rnd : Full_d pairs w P D V) (rnd' : Full_d target (ι w) P' D' V')
    (rnd₂ : Full_d (ip Z₂) (j (ι w)) P₂ D₂ V₂)
    (book : ClosedBook_d M w P K) (book' : ClosedBook_d N₁ (ι w) P' K')

include Z Z' Z₂ inj full ji jf hw py nat py' nat₂ py₂ rnd rnd' rnd₂ book book' in
theoremₛ core_composition (first : CoreImage Z Z' ι w P D K P' D' a a')
    (second : CoreImage Z' Z₂ j (ι w) P' D' K' P₂ D₂ a' a₂) :
    CoreImage Z Z₂ comp w P D K P₂ D₂ a a₂ := by
  obtain_dep ⟨B,S,z,fa,em,od,ba⟩ := ropen_completion_l zf rnd.2.2.1
  have ro : Forest.Regular_d M D V B S z := ⟨fa,em,od⟩
  obtain_dep ⟨g,pr⟩ := exhaustive_probability Z _ _ _ _ _ _ _ hw rnd ro ba
  obtain_dep ⟨B',S',z',fa',em',od',ba'⟩ := ropen_completion_l (ZFC.models_zf_l Z') rnd'.2.2.1
  have ro' : Forest.Regular_d N₁ D' V' B' S' z' := ⟨fa',em',od'⟩
  obtain_dep ⟨g',pr'⟩ := exhaustive_probability Z' _ _ _ _ _ _ _ nat rnd' ro' ba'
  obtain_dep ⟨B₂,S₂,z₂,fa₂,em₂,od₂,ba₂⟩ := ropen_completion_l (ZFC.models_zf_l Z₂) rnd₂.2.2.1
  have ro₂ : Forest.Regular_d N₂ D₂ V₂ B₂ S₂ z₂ := ⟨fa₂,em₂,od₂⟩
  obtain_dep ⟨g₂,pr₂⟩ := exhaustive_probability Z₂ _ _ _ _ _ _ _ nat₂ rnd₂ ro₂ ba₂
  obtain_dep ⟨X,Y,mx,xa,cy,ya⟩ := first
  obtain_dep ⟨U,W,mu,ua,cw,wa⟩ := second
  obtain_dep ⟨T,ct⟩ := cores Z₂ (j (ι w)) P₂ (j (ι K)) (j (ι X))
  have cf := composite_full ι full j jf
  have mt := core_meas Z Z₂ comp (ji.comp inj) cf hw py nat₂ py₂ book ct mx
  obtain_dep ⟨b,hb,tb⟩ := event_of_meas Z₂ nat₂ rnd₂ mt
  have direct : CoreImage Z Z₂ comp w P D K P₂ D₂ a b := ⟨X,T,mx,xa,ct,tb⟩
  have sub := core_path_sub Z hw py Z' ι inj full Z₂ j ji jf nat py' nat₂ py₂ rnd rnd' rnd₂ book book'
    ⟨X,Y,mx,xa,cy,ya⟩ (a' := a') ⟨U,W,mu,ua,cw,wa⟩ direct (a₂ := a₂)
  have a₀ := (fa _).mpr (represents_open Z hw rnd mx xa)
  have a₁ := (fa' _).mpr (represents_open Z' nat rnd' mu ua)
  have mw := core_meas Z' Z₂ j ji jf nat py' nat₂ py₂ book' cw mu
  have ah := (fa₂ _).mpr (represents_open Z₂ nat₂ rnd₂ mw wa)
  obtain_dep ⟨r,_,ar⟩ := pr.1.1.choose_spec.2.2.2 _ a₀
  obtain_dep ⟨s,_,as'⟩ := pr'.1.1.choose_spec.2.2.2 _ a₁
  obtain_dep ⟨t,_,at'⟩ := pr₂.1.1.choose_spec.2.2.2 _ ah
  obtain_dep ⟨p,_,bp⟩ := pr₂.1.1.choose_spec.2.2.2 _ ((fa₂ _).mpr hb)
  have rs := core_price Z Z' ι inj full hw py nat py' rnd ro ba pr rnd' ro' ba' pr'
    book mx cy xa ya ar as'
  have st := core_price Z' Z₂ j ji jf nat py' nat₂ py₂ rnd' ro' ba' pr' rnd₂ ro₂ ba₂ pr₂
    book' mu cw ua wa as' at'
  have rp := core_price Z Z₂ comp (ji.comp inj) cf hw py nat₂ py₂ rnd ro ba pr rnd₂ ro₂ ba₂ pr₂
    book mx ct xa tb ar bp
  have hr := transfer_real Z Z₂ comp (ji.comp inj) cf hw nat₂ (pr.1.2.1 _ _ ar).1
  have hs := transfer_real Z' Z₂ j ji jf nat nat₂ (pr'.1.2.1 _ _ as').1
  have ht := (pr₂.1.2.1 _ _ at').1
  have hp := (pr₂.1.2.1 _ _ bp).1
  have tr := value_trans Z₂ ht hs hr st.2 (transfer_value_eq Z' Z₂ j ji jf rs).2 nat₂
  have eq := charge_rigid Z₂ nat₂ ba₂ pr₂.1 bp at' ((od₂ _ _).mpr ⟨(fa₂ _).mpr hb,ah,sub⟩)
    (value_trans Z₂ ht hr hp tr rp.1 nat₂)
  exact eq ▸ direct

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
