import Formalizations.UniversalNull.Coordinates
import YesMetaZFC.Model.Forcing.Check.Order
import YesMetaZFC.Model.Forcing.Functions.Generic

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

section
variable (M : Structure.{u})
set_predicate FibreRow_d / fibreRow_m (i t f b) bound in M :=
  ⟪∃ p, entry_sat_l(p,i,f) ∧ check_sat_l(b,p,t)⟫
set_predicate FibreName_d / fibreName_m (D b f A) in M :=
  ⟪name_sat_l(D,A) ∧ ∀ t i, entry_sat_l(t,i,A) ↔
    ∃ p, entry_sat_l(p,i,f) ∧ check_sat_l(b,p,t)⟫
end

include Z hb in
theoremₛ bounded_fibre_name (bounded : ∀ p i, ent p i f → M.mem p C ∧ M.mem i D) :
    ∃ A, FibreName_d M D b f A := by
  obtain_dep ⟨K,members,names⟩ := check_image_l zf hb C
  let ρ := ((Definable.nilEnv b).push b).push f
  let φ : BinarySchema 2 := {code := closedₛ[fibreRow_m_freeClosed] fibreRow_m}
  have read t i : φ.denote ρ t i ↔ FibreRow_d M i t f b :=
    readₛ fibreRow_sat_l M Z.1 ((ρ.push t).push i)
  obtain_dep ⟨A,name,_,entries⟩ := name_comp_l M zf φ ρ D K names
  refine ⟨A,name,fun t i => (entries t i).trans ?_⟩
  refine ⟨fun h => (read t i).mp h.2.2,?_⟩
  rintro ⟨p,pi,cp⟩
  exact ⟨(members _).mpr ⟨p,(bounded p i pi).1,cp⟩,
    (bounded p i pi).2,(read t i).mpr ⟨p,pi,cp⟩⟩

include pr hb in
theoremₛ fibre_name : ∃ A, FibreName_d M D b f A := by
  exact bounded_fibre_name Z hb (fun _ _ pi => ⟨pr.1.input_mem_of_pairMember pi,pr.1.output_mem_of_pairMember pi⟩)

variable (nm : FibreName_d M D b f A)
include Z od gen hb nm in
theoremₛ fibre_value (e : M.Domain → (atD Ω).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M D V D Ω t (e x))
    {P' : (atD Ω).Domain} (va : Qval_d M D V D Ω A P') (y : (atD Ω).Domain) :
    (atD Ω).mem y P' ↔ ∃ p i, ent p i f ∧ Ω i ∧ e p = y := by
  refine (qval_mem_l od zf gen va).trans ?_
  constructor
  · rintro ⟨t,i,ti,gi,vy⟩
    obtain_dep ⟨p,pi,cp⟩ := (nm.2 _ _).mp ti
    exact ⟨p,i,pi,gi,qval_unique_l (chk _ _ cp) vy⟩
  rintro ⟨p,i,pi,gi,rfl⟩
  obtain_dep ⟨t,cp,_⟩ := zf_check_l M zf hb p
  exact ⟨t,i,(nm.2 _ _).mpr ⟨p,pi,cp⟩,gi,chk _ _ cp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
