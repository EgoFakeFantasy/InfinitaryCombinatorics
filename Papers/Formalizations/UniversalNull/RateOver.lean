import Formalizations.UniversalNull.StateSquare
import Formalizations.UniversalNull.PriceOver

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
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (iso : Miso_over_d (atD Ω) N₁ (Gval_d M D V D Ω) (fun x y => ι x = y))

include od gen hb top iso in
theoremₛ rate_over (nr : NamedRate_d M w D V b C S f t)
    (ck : Check_d M b H r) (ag : NamedAgreement_d M D V b r I t) :
    ∃ X K, (∀ v, N₁.mem v X ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ ι p = v) ∧
      RatedOn_d (interp Z') (ι w) X (ι S) K ∧ Agrees_d N₁ (ι H) (ι I) K := by
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp hb (top _ (gen.proper _ gp).1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gen gb
  obtain_dep ⟨K,vk⟩ := name_value_l (R := V) (z := D) (U := Ω) nr.1
  obtain_dep ⟨X,src,rate⟩ := name_at Z od gen hb top nr e chk inj full vk
  have keep := read_agreement Z od hb top ag _ gen e chk inj full _ _ (chk _ _ ck) vk
  obtain_dep ⟨m,rel,mi,mo,over⟩ := iso
  have same x : ι x = m (e x) := (over _ _).mp ((gval_check_map_l od zf gen gb e chk _ _).mpr rfl)
  refine ⟨m X,m K,?_,?_⟩
  · intro y
    obtain_dep ⟨x,rfl⟩ := mo y
    refine (rel _ _).symm.trans ((src x).trans ?_)
    exact exists_congr fun p => and_congr_right fun _ => and_congr_right fun _ => by rw [same,mi.eq_iff]
  let η : Env (atD Ω) 6 := ⟨Surface.sp_cons K (Surface.sp_cons (e H) (Surface.sp_cons (e I) (Surface.sp_cons X (Surface.sp_cons (e S) (Surface.sp_cons (e w) (Fin.elim0)))))),fun _ => X⟩
  have ez := preserves_zfc_l od Z gen
  have valid := (extendTest_sat_l (interp ez) ez.1 (ZFC.models_zf_l ez) η).mpr ⟨rate,keep⟩
  rw [same w,same S,same H,same I]
  exact (extendTest_sat_l (interp Z') Z'.1 (ZFC.models_zf_l Z') (image_env_l m η)).mp
    ((formula_image_l m mo rel extendTest_m η).mp valid)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
