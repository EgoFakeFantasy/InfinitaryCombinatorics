import Formalizations.UniversalNull.MeanOrder
import Formalizations.UniversalNull.SumOfErrors

/-! The mean carries the pointwise sum to a sum of the three real
values. All tests use a single finite trial chosen from the filter. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
namespace Average
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}

variable (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g) (ph : Profile_d pairs w J h)
    (add : ∀ a, ∀ ha : M.mem a J,
      RealSum_d pairs w (atVoter Z pf ha) (atVoter Z pg ha) (atVoter Z ph ha))

include add in
theoremₛ total_sum {hw : M.IsOmega w} (n : Mesh Z hw) (dj : M.MemberSubset D J) (fd : fin D) :
    Near (total Z pf n dj fd + total Z pg n dj fd) (total Z ph n dj fd) (size Z hw fd*(1+1)) := by
  have h a (ha : M.mem a J) := sum_error (voter_real Z pf ha) (voter_real Z pg ha)
    (voter_real Z ph ha) (add a ha) n
  have l := sum_bound Z pf pg ph ph n 1 n 1 0 n 1 n 0 (1+1) dj fd (by
    intro a ha
    simpa only [term,mul_one,mul_zero,add_zero] using (h a ha).1)
  have r := sum_bound Z ph ph pf pg n 1 n 0 0 n 1 n 1 (1+1) dj fd (by
    intro a ha
    simpa only [term,mul_one,mul_zero,add_zero] using (h a ha).2)
  simpa only [Near,mul_one,mul_zero,add_zero] using And.intro l r

include add in
theoremₛ mean_sum (hw : M.IsOmega w) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (mr : Mean_d pairs w H f r) (ms : Mean_d pairs w H g s) (mt : Mean_d pairs w H h t) :
    RealSum_d pairs w r s t := by
  apply real_sum (mean_real Z hw tr pf mr) (mean_real Z hw tr pg ms)
    (mean_real Z hw tr ph mt) (1+1+(1+1)+1 : Mesh Z hw)
  intro n
  obtain ⟨U,uh,l⟩ := mean_estimate Z hw tr pf ultra mr n
  obtain ⟨V,vh,r⟩ := mean_estimate Z hw tr pg ultra ms n
  obtain ⟨W,wh,b⟩ := mean_estimate Z hw tr ph ultra mt n
  obtain ⟨L,lh,lu,lv⟩ := tr.2.1.2.2.2 U V uh vh
  obtain ⟨D,di,dl,dw⟩ := common_trial ultra lh wh
  obtain ⟨dj,fd,inh⟩ := tr.1 D di
  have pos := (size_pos (Z := Z) (hw := hw) fd).mpr inh
  have first := (l D (lu D dl) dj fd).add (r D (lv D dl) dj fd)
  have close := (first.trans (total_sum Z pf pg ph add n dj fd)).trans (b D dw dj fd).symm
  rw [← add_mul] at close
  constructor
  · apply unscale Z pos
    simp only [mul_add,mul_one] at close ⊢
    exact close.1
  apply unscale Z pos
  simp only [mul_add,mul_one] at close ⊢
  exact close.2

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
