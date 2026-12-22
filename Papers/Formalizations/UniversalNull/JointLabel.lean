import Formalizations.UniversalNull.DecidePattern
import Formalizations.UniversalNull.ForestProbability
import Formalizations.UniversalNull.OrderPrice
import Formalizations.UniversalNull.DenseProbability

/-! An ultrafilter on the regular opens induces a directed system of labels when compatible labels have meets. -/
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
open Forest Insertion BooleanZF Support
open Samples Samples.Pricing Birth
variable (oc : Cond_order_d M C S C) (hc : M.mem c C) (top : ∀ p, M.mem p C → ent p c S)
    (ro : Regular_d M C S A R z) (voter : State_d pairs A R z U)

/-- Only meets of compatible labels are needed. The underlying order may be a preorder. -/
def CompatibleMeets (M : Structure.{u}) (C S : M.Domain) : Prop :=
  ∀ p q, M.mem p C → M.mem q C → Cmp_d M C S C p q →
    ∃ d, M.mem d C ∧ ent d p S ∧ ent d q S ∧
      ∀ x, M.mem x C → ent x p S → ent x q S → ent x d S

variable (infima : CompatibleMeets M C S)

include oc ro voter infima in
theoremₛ joint_label (xp : Rpr_d C S C x p) (yq : Rpr_d C S C y q)
    (pu : M.mem p U) (qu : M.mem q U) :
    ∃ d a, M.mem d C ∧ ent d x S ∧ ent d y S ∧ Rpr_d C S C d a ∧ M.mem a U := by
  obtain_dep ⟨W,wu,wp,wq⟩ := voter.1.2.2.2 _ pu _ qu
  have ow := (ro.1 _).mp (voter.1.1 _ wu)
  have refinePair r (rw : M.mem r W) : ∃ s, Below_d M C S C s r ∧ ent s x S ∧ ent s y S := by
    have hr := ow.1 _ rw
    obtain_dep ⟨t,tr,tx⟩ := xp.dense_l zf oc (((ro.2.2 _ _).mp wp).2.2 _ rw)
      r (below_refl_l oc hr.1 hr.2)
    obtain_dep ⟨s,st,sy⟩ := yq.dense_l zf oc (((ro.2.2 _ _).mp wq).2.2 _ rw) t tr
    exact ⟨s,below_trans_l oc hr.1 st tr,oc.trans _ _ _ st.1 tr.1 (xp.1.1 _ xp.2.1).1
      st.2.2 tx,sy⟩
  obtain_dep ⟨r,_,rw⟩ := state_point Z ro voter wu
  obtain_dep ⟨s,sr,sx,sy⟩ := refinePair r rw
  obtain_dep ⟨d,hd,dx,dy,great⟩ := infima x y (xp.1.1 _ xp.2.1).1 (yq.1.1 _ yq.2.1).1
    ⟨s,⟨sr.1,sr.2.1,sx⟩,sy⟩
  obtain_dep ⟨a,da⟩ := ropen_condition_l zf oc hd (proper Z hd)
  have ha := (ro.1 _).mpr da.1
  refine ⟨d,a,hd,dx,dy,da,voter.2.1 _ wu _ ha ((ro.2.2 _ _).mpr ⟨voter.1.1 _ wu,ha,?_⟩)⟩
  intro p pw
  have hp := ow.1 _ pw
  apply da.1.2.2 p hp.1 hp.2
  intro t tp
  obtain_dep ⟨k,kt,kx,ky⟩ := refinePair t (ow.2.1 _ _ hp.1 tp pw)
  exact ⟨k,kt,da.1.2.1 _ _ hd ⟨kt.1,kt.2.1,great _ kt.1 kx ky⟩ da.2.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
