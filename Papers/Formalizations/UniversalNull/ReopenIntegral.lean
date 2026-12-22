import Formalizations.UniversalNull.SectionRestrict
import Formalizations.UniversalNull.ActualMarks
import Formalizations.UniversalNull.WeakRecompletion

/-! Reopening a random input commutes with integration of all old sections, for every weak charge on the checked base. -/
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
variable (ord : Cond_order_d M B R B)
    {Ξ : N₁.Domain → Prop} (gg : Generic_d N₁ (ι B) (ι R) (ι B) Ξ)
local_alias "Old" => extension_l M zf B R B (fun p => Ξ (ι p))
local_alias "New" => extension_l N₁ (ZFC.models_zf_l Z') (ι B) (ι R) (ι B) Ξ
local_alias "qv" => Qval_d M B R B (fun p => Ξ (ι p))
local_alias "qv'" => Qval_d N₁ (ι B) (ι R) (ι B) Ξ
open Samples Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh RandomInput
variable (step : Two_step_d M B R B b A T W C S) (big : Cond_order_d M C S C)
    (reg : Forest.Regular_d M C S D V z) (alg : BooleanZF.Cba_d pairs D V z)
    (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)
    (ck : Check_d M b w k) (bn : BookName_d M B R k t l)
    (ev : PoolEval_d M B b W r) (ng : Gname_d (M := M) B b G) (fu : fn U D Q)
    (codes : ∀ Y u, ent Y u U → RepresentativeName_d M u Y B R b k t A G r)
variable {P' A' T' t' W' C' S' D' V' k' h' O' : N₁.Domain}
    (py' : N₁.IsPowerSetOf P' (ι w))
    (names' : FactorNames_d N₁ (ι B) (ι R) A' T' t')
    (step' : Two_step_d N₁ (ι B) (ι R) (ι B) (ι b) A' T' W' C' S')
    (big' : Cond_order_d N₁ C' S' C') (reg' : Forest.Regular_d N₁ C' S' D' V' (ι z))
    (alg' : BooleanZF.Cba_d target D' V' (ι z))
    (ck' : Check_d N₁ (ι b) (ι w) k')
    (varied : Varying_d N₁ (ι D) (ι U) (ι B) (ι R) k' t' (ι l) C' O')
    (ff : N₁.IsSetFunctionFromTo target h' (ι D) D')
    (map : ∀ a Y, Entry_d N₁ a Y h' ↔ N₁.mem a (ι D) ∧ EventClosure_d N₁ C' S' O' a Y)
local_alias "ordN" => image_cond_order_l kp Z'.1 ι inj full ord
local_alias "gs" => old_generic Z Z' ι inj full gg
local_alias "oz" => preserves_zfc_l ord Z gs
local_alias "nz" => preserves_zfc_l ordN Z' gg
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "hitOld" => Prefix.InFiber M Z B R (fun p => Ξ (ι p))
local_alias "hitNew" => Prefix.InFiber N₁ Z' (ι B) (ι R) Ξ
variable (e : M.Domain → (Old).Domain) (ee : Function.Injective e)
    (ef : ∀ a y, (Old).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ce : ∀ a v, Check_d M b a v → qv v (e a))
    (e' : N₁.Domain → (New).Domain) (ei' : Function.Injective e')
    (ef' : ∀ a y, (New).mem y (e' a) ↔ ∃ x, N₁.mem x a ∧ e' x = y)
    (ce' : ∀ a v, Check_d N₁ (ι b) a v → qv' v (e' a))
    (j : (Old).Domain → (New).Domain) (ji : Function.Injective j)
    (jf : ∀ a y, (New).mem y (j a) ↔ ∃ x, (Old).mem x a ∧ j x = y)
    (jv : ∀ s a, qv s a → qv' (ι s) (j a))
variable {P₀ A₀' T₀' L₀' E₀' Γ X₀' Y₀' H₀' K₀' z₀' g₀' : (Old).Domain}
    {P₁ A₁' T₁' X₁' Y₁' H₁' K₁' z₁' g₁' : (New).Domain}
    (va : qv A A₀') (vt : qv T T₀') (vp : qv t P₀)
    (va' : qv' A' A₁') (vt' : qv' T' T₁') (vp' : qv' t' P₁)
    (gb : Ξ (ι b)) (vl : qv l L₀') (vr : qv r E₀') (vg : qv G Γ)
variable (nr : Name_d M B r)
    (seq : Nat → N₁.Domain) (onto : Function.Surjective seq)
variable {K' H' F' E' X' Q' : N₁.Domain}
    (base : Forest.Regular_d M B R K H z) (ba : BooleanZF.Cba_d pairs K H z)
    (base' : Forest.Regular_d N₁ (ι B) (ι R) K' H' (ι z)) (ba' : BooleanZF.Cba_d target K' H' (ι z))
    (table : ActualTable_d zf w B R b W t A T D F z V K E X)
    (table' : ActualTable_d (ZFC.models_zf_l Z') (ι w) (ι B) (ι R) (ι b) W' t' A' T' D' F' (ι z) V' K' Q' X')

include Z Z' inj full hw py ord step reg top names ck bn ev ng fu codes py' names' step' big' reg'
  ck' varied ff map nr onto base ba base' ba' table table' in
theoremₛ reopen_integral {σ' : N₁.Domain} (price : Charge_d target (ι w) (ι K) (ι H) (ι z) σ') :
    ∃ τ, Charge_d target (ι w) K' H' (ι z) τ ∧
      (∀ Y r s, Entry_d N₁ Y r σ' → Entry_d N₁ Y s τ → ValueEq_d N₁ r s) ∧
      ∀ v, SectionIntegral_d target (ι w) K' H' (ι z) τ X' v →
        ∃ u, Charge_d target (ι w) (ι D) (ι V) (ι z) u ∧
          SectionIntegral_d target (ι w) (ι K) (ι H) (ι z) σ' (ι X) u ∧ Marginal_d N₁ h' u v := by
  obtain_dep ⟨τ,ct,ext⟩ := weak_recompletion Z hw Z' ι inj full ord step.base base ba base' ba' price
  obtain_dep ⟨L,hom,id⟩ := open_hom Z Z' ι inj full ord base ba base' ba'
  have src := (boolean_iff Z').mp (transfer_finite_boolean Z Z' ι inj full ba)
  have hn := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  have real := checked_realizations Z hw py Z' ι inj full ord step reg top names table
  have tab : Pricing.Table_d M w D K X := by
    obtain ⟨_,_,_,_,_,_,_,tab⟩ := table
    exact tab
  have small : ∀ x, N₁.mem x (ι D) → ∀ n, N₁.mem n (ι w) → ∀ k, N₁.mem k (ι w) →
      ∀ Y, Mark_d N₁ (ι X) x n k Y → N₁.mem Y (ι K) := by
    intro x hx n hn k hk Y m
    obtain ⟨x₀,hx₀,rfl⟩ := (full _ _).mp hx
    obtain ⟨n₀,hn₀,rfl⟩ := (full _ _).mp hn
    obtain ⟨k₀,hk₀,rfl⟩ := (full _ _).mp hk
    obtain ⟨Y,my,rfl⟩ := (checked_mark Z Z' ι inj full).mp m
    exact (im).mpr (mark_mem tab hx₀ hn₀ hk₀ my)
  refine ⟨τ,ct,ext,?_⟩
  intro v jnt
  apply section_restrict Z' hn ordN base' ba' src hom id small seq onto
    (checked_table Z Z' ι inj full base base' tab) real price ct ext jnt
  intro x y xy
  obtain ⟨x,_,rfl⟩ := (full _ _).mp (ff.input_mem_of_pairMember xy)
  exact actual_mark_agreement Z hw py Z' ι inj full ord step reg top names ck bn ev ng fu codes py'
    names' step' big' reg' ck' varied ff map nr seq onto base' table table' xy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
