import Formalizations.UniversalNull.LabelledGeneric
import Formalizations.UniversalNull.MarkRelation
import Formalizations.UniversalNull.InsideExtension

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
local_alias "pulled" => Pull_generic_d M W Δ
local_alias "first" => First_generic_d M v L pulled
local_alias "Base" => extension_l M zf v L v first
local_alias "Stage" => extension_l M zf e J e Δ
local_alias "second" => Second_generic_d M zf v L v first pulled

include ord step dst nt dense oe pre mark gen in
theoremₛ mark_generic (gu : Δ u) (j : M.Domain → (Stage).Domain)
    (check : ∀ x t, Check_d M u x t → Qval_d M e J e Δ t (j x)) :
    ∃ _bg : Generic_d M v L v first, first d ∧
    ∃ ι : M.Domain → (Base).Domain,
      (∀ x t, Check_d M d x t → Qval_d M v L v first t (ι x)) ∧ Function.Injective ι ∧
      (∀ x y, (Base).mem y (ι x) ↔ ∃ p, M.mem p x ∧ ι p = y) ∧
    ∃ D' J', Qval_d M v L v first A D' ∧ Qval_d M v L v first T J' ∧
      Generic_d (Base) D' J' D' (second D' J') ∧
      (∀ x, M.mem x P → ∀ p, M.mem p s → (Seen M μ x p Δ ↔
        ∃ a, second D' J' a ∧ Label_d (Base) a (ι k) (ι x) (ι p))) ∧
    ∃ σ : (Base).Domain → (Stage).Domain, Function.Injective σ ∧
      (∀ x y, (Stage).mem y (σ x) ↔ ∃ q, (Base).mem q x ∧ σ q = y) ∧
      (∀ x, σ (ι x) = j x) ∧ ∃ Y, ∀ y, (Stage).mem y Y ↔ ∃ q, second D' J' q ∧ σ q = y := by
  obtain_dep ⟨cg,iso⟩ := label_generic Z dst dense oe gen gu j check
  obtain_dep ⟨bg,gd,D',J',I',va,vt,_,co,gg,ι,chk,all,inj,over⟩ :=
    two_step_factors_over_l ord zf step dst nt pre cg
  refine ⟨bg,gd,ι,chk,inj,all,D',J',va,vt,two_step_second_l ord zf step dst pre cg va vt,?_,
    inside_extension (preserves_zfc_l ord Z bg) co gg ι j (over.symm_l.trans_l iso)⟩
  intro x hx p hp
  exact (mark_seen mark dense oe gen hx hp).trans (condition_iff Z ord step dst nt cg bg gd ι chk va vt)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
