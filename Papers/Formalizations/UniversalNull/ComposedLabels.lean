import Formalizations.UniversalNull.PrescribedGeneric
import Formalizations.UniversalNull.MarkRelation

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
open Forest RandomInput Insertion
variable (ord : Cond_order_d M v L v) (step : Two_step_d M v L v d A T U C K)
    (dst : Cond_order_d M C K C) (nt : Name_d M v T)

    (dense : Dmap_d C K C e J e W) (oe : Cond_order_d M e J e)
    (pre : Forces_d M v L v (preord_m (.bound 0) (.bound 1)) (ord_env_l M A T) d)
    (mark : MarkRelation_d M v L d k P s C W e J μ)
    {Δ : M.Domain → Prop} (gen : Generic_d M e J e Δ)

variable {Ψ Γ : M.Domain → Prop} (cg : Generic_d M C K C Ψ)
    (bg : Generic_d M v L v Γ) (gd : Γ d)
local_alias "At" => extension_l M zf v L v Γ
variable (ι : M.Domain → (At).Domain)
    (chk : ∀ x t, Check_d M d x t → Qval_d M v L v Γ t (ι x))
    {D' J' : (At).Domain} (va : Qval_d M v L v Γ A D') (vt : Qval_d M v L v Γ T J')

include Z ord step dst nt cg bg gd chk va vt in
theoremₛ composed_labels (eq : First_generic_d M v L Ψ = Γ) :
    (∃ y, Ψ y ∧ LabelCondition_d M v L d k x p y) ↔
      ∃ a, Second_generic_d M zf v L v Γ Ψ D' J' a ∧ Label_d (At) a (ι k) (ι x) (ι p) := by
  subst Γ
  exact condition_iff Z ord step dst nt cg bg gd ι chk va vt

include Z dst dense oe cg in
theoremₛ prescribe_stage (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ Δ, Generic_d M e J e Δ ∧ ∀ p, Ψ p → Pull_generic_d M W Δ p := by
  have reg := dense.regular_l oe
  obtain_dep ⟨r,gr⟩ := cg.inhabited
  obtain_dep ⟨y,ry⟩ := reg.total r (cg.proper _ gr).1 (cg.proper _ gr).2
  obtain_dep ⟨Δ,g,_,fix⟩ := prescribed_generic Z dst oe reg cg enum onto (active_image reg cg gr ry)
  refine ⟨Δ,g,?_⟩
  intro p gp
  obtain_dep ⟨z,pz⟩ := reg.total _ (cg.proper _ gp).1 (cg.proper _ gp).2
  exact ⟨z,pz,(fix _ _ pz).mp gp⟩

include Z ord step dst nt dense oe mark bg gd chk va vt in
theoremₛ constant_lift (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (co : Cond_order_d (At) D' J' D') (hp : M.mem p s)
    {a' : (At).Domain} (ha : (At).mem a' D')
    (constant : ∀ x, M.mem x P → Label_d (At) a' (ι k) (ι x) (ι p)) :
    ∃ Δ, Generic_d M e J e Δ ∧ ∀ x, M.mem x P → Seen M μ x p Δ := by
  obtain_dep ⟨lst,full⟩ := extension_countable_l zf (B := v) (R := L) (z := v) (G := Γ) enum onto
  obtain_dep ⟨Ω,g,ga⟩ := internal_generic_l co lst full ha (proper (preserves_zfc_l ord Z bg) ha)
  obtain ⟨g',first,second⟩ := two_step_compose_l ord zf bg step dst gd va vt g
  obtain_dep ⟨Δ,gen,fix⟩ := prescribe_stage Z dst dense oe g' enum onto
  refine ⟨Δ,gen,?_⟩
  intro x hx
  obtain_dep ⟨y,gy,cond⟩ := (composed_labels Z ord step dst nt g' bg gd ι chk va vt
    (funext fun a => propext (first a))).mpr ⟨a',(second _).mp ga,constant _ hx⟩
  exact (mark_seen mark dense oe gen hx hp).mpr ⟨y,fix y gy,cond⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
