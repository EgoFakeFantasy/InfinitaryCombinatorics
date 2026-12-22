import Formalizations.UniversalNull.FibreRows
import Formalizations.UniversalNull.SectionExtension

/-! The early section preserves survival in both directions. Only forward survival is needed for the projection of a common strengthening. -/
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
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
variable (ou : Cond_order_d M U T U) (right : Projection_d pairs U T D V g)
    (sec : Section_d pairs U T D V g L) (hc : M.mem c U) (high : ∀ u, M.mem u U → ent u c T)
variable (ph : Projection_d pairs X R U T h)
    (pa : Projection_d pairs X R C S a) (up : Section_d pairs X R C S a I)
    (square : ∀ p x i j, ent p x I → ent p i f → ent x j h → ent i j L)
    {Ξ : M.Domain → Prop} (gg : Generic_d M U T U Ξ)
local_alias "slice" => projected M D V g Ξ
local_alias "atU" => extension_l M zf U T U Ξ
local_alias "zu" => preserves_zfc_l ou Z gg

include od pr sec ph up square gg in
theoremₛ limit_live (px : ent p x I) : Accepted M f slice p ↔ Accepted M h Ξ x := by
  obtain_dep ⟨i,_,pi⟩ := pr.1.2.2 _ (up.1.input_mem_of_pairMember px)
  obtain_dep ⟨j,_,xj⟩ := ph.1.2.2 _ (up.1.output_mem_of_pairMember px)
  have ij := square _ _ _ _ px pi xj
  rw [live_at Z pr pi,live_at Z ph xj,← section_pull Z od sec gg]
  exact ⟨fun ⟨y,iy,gy⟩ => sec.1.1.2 _ _ _ iy ij ▸ gy,fun gj => ⟨j,ij,gj⟩⟩

include od oc pr sec ph pa up square gg in
theoremₛ limit_meet (px : ent p x I) (qy : ent q y I)
    (hz : M.mem z X) (az : Accepted M h Ξ z) (zx : ent z x R) (zy : ent z y R) :
    ∃ r, M.mem r C ∧ Accepted M f slice r ∧ ent r p S ∧ ent r q S := by
  obtain_dep ⟨r,hr,zr⟩ := pa.1.2.2 _ hz
  obtain_dep ⟨s,hs,rs⟩ := up.1.2.2 _ hr
  have zs := (up.2.2 _ _ _ _ zr rs).mpr (oc.refl _ hr)
  have ar := (limit_live Z od pr sec ph up square gg rs).mpr (live_up Z ph gg az hs zs)
  exact ⟨r,hr,ar,(up.2.2 _ _ _ _ zr px).mp zx,(up.2.2 _ _ _ _ zr qy).mp zy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
