import Formalizations.UniversalNull.TestFlags
import Formalizations.UniversalNull.StageRefinement
import Formalizations.UniversalNull.TestTransport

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
include prep gen in
theoremₛ capture_test (he : M.mem e D) (hit : ∃ x, M.mem x e ∧ Ω x) (gp : Ω p)
    (size : card T a) (b t : M.Domain) :
    ∃ d q W, M.mem d D ∧ ent d e S ∧ M.mem q d ∧ Ω q ∧ ent q p R ∧
      ∀ Γ, Generic_d M B R B Γ → Γ b → (∃ x, M.mem x d ∧ Γ x) →
      ∀ u : M.Domain → (Ext Γ).Domain, (∀ a z, Check_d M b a z → Qval_d M B R B Γ z (u a)) →
      ∀ Y, Qval_d M B R B Γ t Y → ∀ x, M.mem x T →
        ((Ext Γ).mem (u x) Y ↔ Flag M W (fun r => M.mem r d ∧ Γ r) x) := by
  obtain_dep ⟨x,xe,gx⟩ := hit
  obtain_dep ⟨r,gr,rp,rx⟩ := gen.directed p x gp gx
  have hr := gen.proper _ gr
  obtain_dep ⟨v,hv,rv⟩ := prep.sys.located r hr.1 hr.2
  have ve := prep.sys.drop v e hv he r x rv xe rx
  obtain_dep ⟨W,K,bits,meaning⟩ := RowQuotient.name_bits Z prep.sys.order T b t
  obtain_dep ⟨d,hd,dv,meet,cap⟩ := generic_capture Z prep.sys gen prep.omega prep.inf prep.unc
    prep.ccc prep.play hv ⟨r,rv,gr⟩ size W
  obtain_dep ⟨q,⟨qd,gq⟩,qr⟩ := prep.sys.refine_hit Z gen hd meet hv dv rv gr
  refine ⟨d,q,W,hd,prep.sys.trans _ _ _ hd hv he dv ve,qd,gq,
    prep.sys.order.trans _ _ _ (gen.proper _ gq).1 hr.1 (gen.proper _ gp).1 qr rp,?_⟩
  intro Γ γ bt gate u check Y ty i hi
  exact (meaning Γ γ bt u check Y ty i hi).1.trans (read_row Z prep.sys γ hd gate cap hi
    (fun p q hp qp => (bits.down p q hp qp.1 qp.2.2 i).1))

include py prep gen gb chk in
theoremₛ local_test (bk : Book_d M w P T) (he : M.mem e D) (hp : M.mem p e) (gp : Ω p)
    (rel : ∀ x y, ent x y V ↔ M.mem x e ∧ M.mem y e ∧ ent x y R)
    (sr : M.SuccessorOf r i)
    (flags : Flags pairs w T i W (fun q => M.mem q e ∧ Ω q)) :
    ∃ (j : M.Domain → (loc).Domain) (Q O : (loc).Domain),
      (∀ x t, Check_d M p x t → Qval_d M e V e (fun q => M.mem q e ∧ Ω q) t (j x)) ∧
      (∀ x y, (loc).mem y (j x) ↔ ∃ a, M.mem a x ∧ j a = y) ∧ Function.Injective j ∧
      (loc).IsPowerSetOf Q (j w) ∧ Open_d (loc) (j w) Q O ∧
      (∀ x, (loc).mem x O ↔ (loc).mem x Q ∧ ∃ b, M.mem b T ∧
        Flag M W (fun q => M.mem q e ∧ Ω q) b ∧ InTree_d (loc) (j w) (j b) x) ∧
      ∀ z : (loc).Models ZFC, Light_d (pairing z) (j w) Q (j r) O := by
  have ord := prep.sys.restricted_order Z he rel
  obtain_dep ⟨g,j,_,check,all,one,_⟩ := prep.sys.restriction Z gen he rel hp gp gb ι chk
  have nz := preserves_zfc_l ord Z g
  obtain_dep ⟨Q,powQ⟩ := ZF.exists_powerSet (ZFC.models_zf_l nz) (j w)
  obtain_dep ⟨U,sub,rows⟩ := evaluate_rows Z ord g ⟨hp,gp⟩ j check all one T W
  have code := (flags_iff Z prep.omega py nz j one all bk rows sub).mpr flags
  obtain_dep ⟨O,op,light,read⟩ := read_new_test Z prep.omega py nz j one all bk powQ sr code
  exact ⟨j,Q,O,check,all,one,powQ,op,fun x => (read x).trans
    (and_congr Iff.rfl (entered_iff j all rows sub)),fun _ => light⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
