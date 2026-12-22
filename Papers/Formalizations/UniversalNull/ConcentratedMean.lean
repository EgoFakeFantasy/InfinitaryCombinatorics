import Formalizations.UniversalNull.VoteIndicator

/-! If the comparison holds for voters on an almost full event at mesh n, the two means satisfy it with at most five additional units. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
open Forest Insertion Samples.Disintegration RandomInput
variable (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g) (ph : Profile_d pairs w J h)

include tr ultra pf pg in
theoremₛ concentrated_mean (mr : Mean_d pairs w H f r) (ms : Mean_d pairs w H g s)
    (lim : Limit_d pairs w H F x v) (hu : UnitReal_d pairs w u) (uv : ValueLE_d M u v)
    (n c : Mesh Z hw) (large : n ≤ digit hu n + 1)
    (on : ∀ j, ∀ hj : M.mem j J, Samples.Vote_d M F x j → term Z pf n hj ≤ term Z pg n hj + c) :
    digit (mean_real Z hw tr pf mr) n ≤ digit (mean_real Z hw tr pg ms) n + (c+(1+1)+(1+1)+1) := by
  obtain_dep ⟨h,t,ph,mt,eq,yes,no⟩ := vote_mean Z hw tr ultra lim
  have ht := mean_real Z hw tr ph mt
  have hv := real_limit Z hw tr ultra lim
  have ut := value_trans Z hu hv ht uv eq.2 hw
  have high : n ≤ digit ht n + (1+1) := by
    rw [← add_assoc]
    exact le_trans large (add_le_add_left ((value_le hu ht).mp ut n) _)
  obtain_dep ⟨U,uh,l⟩ := mean_estimate Z hw tr pf ultra mr n
  obtain_dep ⟨V,vh,b⟩ := mean_estimate Z hw tr ph ultra mt n
  obtain_dep ⟨W,wh,q⟩ := mean_estimate Z hw tr pg ultra ms n
  obtain_dep ⟨L,lh,lu,lv⟩ := tr.2.1.2.2.2 U V uh vh
  obtain_dep ⟨D,di,dl,dw⟩ := common_trial ultra lh wh
  obtain_dep ⟨dj,fd,inh⟩ := tr.1 D di
  let d := size Z hw fd
  have pos : 0 < d := (size_pos (Z := Z) (hw := hw) fd).mpr inh
  have mid := sum_bound Z pf ph pg pg n 1 n 1 0 n 1 n 0 (n+c) dj fd (by
    intro j hj
    simp only [mul_one,mul_zero,add_zero]
    by_cases v : Samples.Vote_d M F x j
    · rw [yes j hj v n,add_comm n c,← add_assoc]
      exact add_le_add_left (on j hj v) _
    rw [no j hj v n,add_zero]
    exact le_trans (term_le Z pf n hj) (le_trans (le_add_of_nonneg_right c.nonneg)
      (le_add_of_nonneg_left (Mesh.nonneg _))))
  simp only [mul_one,mul_zero,add_zero] at mid
  have lower := ((l D (lu D dl) dj fd).add (b D (lv D dl) dj fd)).1
  have upper := (q D dw dj fd).2
  let a := digit (mean_real Z hw tr pf mr) n
  let b' := digit (mean_real Z hw tr pg ms) n
  apply unscale Z pos
  refine le_of_add_le_add_right (show a*d + n*d ≤ b'*d + d*(c+(1+1)+(1+1)+1) + n*d from ?_)
  calc
    _ ≤ a*d + (digit ht n + (1+1))*d := add_le_add_right (mul_le_mul_of_nonneg_right high d.nonneg) _
    _ = a*d + digit ht n*d + (1+1)*d := by rw [add_mul,add_assoc]
    _ ≤ total Z pf n dj fd + total Z ph n dj fd + (d+d) + (1+1)*d := add_le_add_left lower _
    _ ≤ total Z pg n dj fd + d*(n+c) + (d+d) + (1+1)*d :=
      add_le_add_left (add_le_add_left mid _) _
    _ ≤ b'*d + d + d*(n+c) + (d+d) + (1+1)*d :=
      add_le_add_left (add_le_add_left (add_le_add_left upper _) _) _
    _ = _ := by simp only [mul_add,add_mul,mul_one,one_mul,mul_comm d n]; ac_rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
