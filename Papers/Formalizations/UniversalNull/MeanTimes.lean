import Formalizations.UniversalNull.GridProduct
import Formalizations.UniversalNull.MeanOrder

/-! Constant factors pass through the mean. It suffices that the grid
comparison hold for each voter with an error of one cell. -/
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

variable (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g)

theoremₛ total_times {hw : M.IsOmega w} (n k : Mesh Z hw)
    (le : ∀ a, ∀ ha : M.mem a J, Near (term Z pf n ha * k) (term Z pg n ha * n) n)
    (dj : M.MemberSubset D J) (fd : fin D) :
    Near (total Z pf n dj fd * k) (total Z pg n dj fd * n) (size Z hw fd * n) := by
  have l := sum_bound Z pf pf pg pg n k n 0 0 n n n 0 n dj fd (by
    intro a ha
    simpa only [mul_zero,add_zero] using (le a ha).1)
  have h := sum_bound Z pg pg pf pf n n n 0 0 n k n 0 n dj fd (by
    intro a ha
    simpa only [mul_zero,add_zero] using (le a ha).2)
  simpa only [Near,mul_zero,add_zero] using And.intro l h

theoremₛ mean_times (hw : M.IsOmega w) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (hr : UnitReal_d pairs w r) (ms : Mean_d pairs w H f s) (mt : Mean_d pairs w H g t)
    (le : ∀ a, ∀ ha : M.mem a J, ∀ n : Mesh Z hw,
      Near (term Z pf n ha * digit hr n) (term Z pg n ha * n) n) :
    ProductValue_d pairs w r s t := by
  have hs := mean_real Z hw tr pf ms
  have ht := mean_real Z hw tr pg mt
  apply (product_iff (Z := Z) hr hs ht hw).mpr
  refine ⟨1+1+1,?_⟩
  intro n
  obtain ⟨U,uh,l⟩ := mean_estimate Z hw tr pf ultra ms n
  obtain ⟨V,vh,h⟩ := mean_estimate Z hw tr pg ultra mt n
  obtain ⟨D,di,du,dv⟩ := common_trial ultra uh vh
  obtain ⟨dj,fd,inh⟩ := tr.1 D di
  let d := size Z hw fd
  have pos := (size_pos (Z := Z) (hw := hw) fd).mpr inh
  have first := ((l D du dj fd).scale (digit hr n)).weaken
    (mul_le_mul_of_nonneg_left (digit_le hr n) (Mesh.nonneg d))
  have mid := total_times Z pf pg n (digit hr n) (fun a ha => le a ha n) dj fd
  have close := (first.trans mid).trans ((h D dv dj fd).symm.scale n)
  apply Near.cancel (p := d) _ pos
  rw [mul_comm (digit hr n),mul_right_comm (digit hs n),mul_right_comm (digit ht n)]
  have eq : (1+1+1)*n*d = d*n+d*n+d*n := by
    simp only [add_mul,one_mul,mul_comm n d]
  rw [eq]
  exact close

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
