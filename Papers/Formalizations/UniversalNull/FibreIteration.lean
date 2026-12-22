import Formalizations.UniversalNull.FibreName
import YesMetaZFC.Model.Forcing.Ground.CheckPool
import YesMetaZFC.Model.Forcing.TwoStep.Order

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
local_alias "atD" => extension_l M zf D V D

include od oc pr hb in
theoremₛ fibre_iteration_pre (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ A T W X Y, FibreName_d M D b f A ∧ Check_d M b S T ∧
      Two_step_d M D V D b A T W X Y ∧ Cond_order_d M X Y X ∧
      Forces_d M D V D (preord_m (.bound 0) (.bound 1)) (ord_env_l M A T) b := by
  obtain_dep ⟨A,nm⟩ := fibre_name Z pr hb
  obtain_dep ⟨T,ct,nt,_⟩ := zf_check_l M zf hb S
  have pre : Forces_d M D V D (preord_m (.bound 0) (.bound 1)) (ord_env_l M A T) b := by
    apply forces_countable_l od zf enum onto _ (preord_m_freeClosed _ _ rfl rfl) _
      (Fin.cases nm.1 (Fin.cases nt (fun i => i.elim0))) hb (proper Z hb)
    intro Ω gen gb η val
    obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gen gb
    have ez := preserves_zfc_l od Z gen
    have order := image_cond_order_l kp ez.1 e inj full oc
    have sub : (atD Ω).MemberSubset (η.bound 0) (e C) := by
      intro y hy
      obtain_dep ⟨p,i,pi,_,rfl⟩ := (fibre_value Z od gen hb nm e chk (val 0) y).mp hy
      exact (image_member_l e inj full).mpr (pr.1.input_mem_of_pairMember pi)
    have eq : η.bound 1 = e S := qval_unique_l (val 1) (chk _ _ ct)
    apply (preord_sat_l ez.1 η .newest (.bound 1)).mpr
    change Preord_d (atD Ω) (η.bound 0) (η.bound 1)
    rw [eq]
    exact ⟨fun x hx => order.refl _ (sub _ hx),
      fun x y z hx hy hz => order.trans _ _ _ (sub _ hx) (sub _ hy) (sub _ hz)⟩
  obtain_dep ⟨W,X,Y,_,step,big⟩ := two_step_l od zf nm.1 nt hb pre
  exact ⟨A,T,W,X,Y,nm,ct,step,big,pre⟩

include od oc pr hb in
theoremₛ fibre_iteration (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ A T W X Y, FibreName_d M D b f A ∧ Check_d M b S T ∧
      Two_step_d M D V D b A T W X Y ∧ Cond_order_d M X Y X := by
  obtain_dep ⟨A,T,W,X,Y,nm,ct,step,big,_⟩ := fibre_iteration_pre Z od oc pr hb enum onto
  exact ⟨A,T,W,X,Y,nm,ct,step,big⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
