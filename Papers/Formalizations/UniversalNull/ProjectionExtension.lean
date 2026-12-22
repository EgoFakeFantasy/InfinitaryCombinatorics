import Formalizations.UniversalNull.ProjectionEvent
import Formalizations.UniversalNull.FactorBridge

/-! A projection gives a full embedding of the smaller generic extension into the larger one. This uses the existing occurrence and stage theorems, with no section of the projection. -/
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

include od oc pr hb top gg in
theoremₛ projected_extension (gc : Ξ c)
    (j : M.Domain → (atD (projected M D V f Ξ)).Domain)
    (cj : ∀ x t, Check_d M b x t → Qval_d M D V D (projected M D V f Ξ) t (j x))
    (e : M.Domain → (atC Ξ).Domain)
    (ce : ∀ x t, Check_d M c x t → Qval_d M C S C Ξ t (e x)) :
    ∃ m : (atD (projected M D V f Ξ)).Domain → (atC Ξ).Domain, Function.Injective m ∧
      (∀ x u, (atC Ξ).mem u (m x) ↔ ∃ a, (atD (projected M D V f Ξ)).mem a x ∧ m a = u) ∧
      ∀ x, m (j x) = e x := by
  obtain_dep ⟨A,R,z,fam,empty,order,alg⟩ := ropen_completion_l zf oc
  have ro : Regular_d M C S A R z := ⟨fam,empty,order⟩
  obtain_dep ⟨H,occ,law⟩ := projection_events Z od pr
  obtain_dep ⟨F,ff,read⟩ := occurrence_map Z oc ro D H
  have rm := occurrence_regular Z oc ro occ ff read
  have high := occurrence_top Z oc occ ff read od hb top
  let U := fun X => M.mem X A ∧ ∃ p, Ξ p ∧ M.mem p X
  have gu : Generic_d M A R z U := generic_completion Z oc ro gg
  have uc : U C := ⟨(fam _).mpr (full_open Z C S),c,gc,(gg.proper c gc).1⟩
  have eq : Pull_generic_d M F U = projected M D V f Ξ := by
    rw [← law _ gg]
    funext i
    apply propext
    rw [← pull_occurrence Z oc ff read gg i]
    exact ⟨fun ⟨Y,y,_,hit⟩ => ⟨Y,y,hit⟩,
      fun ⟨Y,y,hit⟩ => ⟨Y,y,ff.output_mem_of_pairMember y,hit⟩⟩
  have oa := boolean_order Z alg
  obtain_dep ⟨k,ck,_,_⟩ := check_map_l oa zf gu uc
  have ext := stage_extension_l od oa zf rm gu ⟨b,C,(high C).mpr rfl,uc⟩
  rw [eq] at ext
  obtain_dep ⟨h,values,full,inj⟩ := ext
  obtain_dep ⟨l,mem,li,onto,over⟩ := (completion_over Z oc gg ro alg k ck).symm_l
  refine ⟨l ∘ h,li.comp inj,?_,?_⟩
  · intro x u
    obtain ⟨v,rfl⟩ := onto u
    exact (mem v (h x)).symm.trans ((full x v).trans
      (exists_congr fun a => and_congr Iff.rfl (li.eq_iff).symm))
  intro x
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb x
  obtain_dep ⟨t,ct,_⟩ := zf_check_l M zf (gu.proper _ uc).1 x
  have kx := qval_unique_l (ck _ _ ct) (values _ _ _ (cj _ _ cs) (nmap_check_l zf high cs ct))
  exact ((gval_check_map_l oc zf gg gc e ce x _).mp ((over _ _).mp kx)).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
