import Formalizations.UniversalNull.UniformRows
import Formalizations.UniversalNull.GridTranspose
import Formalizations.UniversalNull.GridProduct

/-! Integrate a pointwise sum estimate over an arbitrary panel. The full error stays explicit on each internal mesh. -/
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
variable {w P X T R b D V k l m n i j q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
namespace Average
variable {hw : M.IsOmega w} {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
open YesMetaZFC.SetTheory.Internal
variable (p : Profiles_d pairs w I J G) (n : Mesh Z hw)
    (ei : M.MemberSubset E I) (dj : M.MemberSubset D J) (fe : fin E) (fd : fin D)
variable (pf : Profile_d pairs w I f)
    (tr : Trials_d pairs w J L H)
    (ultra : FilterZF.Maximal_d (ℳ := M) L H)

variable (q' : Profiles_d pairs w J I R) (pg : Profile_d pairs w J g)
    (flip' : Transposed_d M I J G R)
    (means : RowMeans_d pairs w I H f G) (fi : fin I)
    (mr : Mean_d pairs w H g r)

include p q' flip' means ultra in
theoremₛ interchange (a c : Mesh Z hw)
    (point : ∀ j, ∀ hj : M.mem j J,
      Near (term Z pg n hj * a) (total Z (row_profile Z q' hj) n (fun _ h => h) fi) c) :
    Near (digit (mean_real Z hw tr pg mr) n * a) (total Z pf n (fun _ h => h) fi)
      (a+c+(size Z hw fi+size Z hw fi)) := by
  obtain_dep ⟨U,uh,first⟩ := mean_estimate Z hw tr pg ultra mr n
  obtain_dep ⟨V,vh,last⟩ := uniform_sum Z p n pf tr ultra fi means
  obtain_dep ⟨D,di,du,dv⟩ := common_trial ultra uh vh
  obtain_dep ⟨dj,fd,inh⟩ := tr.1 _ di
  have middle := grid_estimate Z q' n dj (fun _ h => h) fd fi pg a c point
  have end' := last D dv dj fd
  rw [grid_transpose Z p n (fun _ h => h) dj fi fd q' flip'] at end'
  have close := (((first D du dj fd).scale a).trans middle).trans end'.symm
  rw [mul_right_comm _ (size Z hw fd) a,mul_comm (size Z hw fd) a,
    mul_comm (size Z hw fd) c,mul_add (size Z hw fi)] at close
  apply Near.cancel _ ((size_pos (Z := Z) (hw := hw) fd).mpr inh)
  simp only [add_mul]
  exact close

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
