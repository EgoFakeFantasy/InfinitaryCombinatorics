import Formalizations.UniversalNull.MeanOrder
import Formalizations.UniversalNull.ValuePositive

/-! A fixed positive lower estimate on a positive Boolean event suffices
for strict positivity of the mean. -/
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

theoremₛ lower_total (hw : M.IsOmega w) (pf : Profile_d pairs w J f) (n k : Mesh Z hw)
    (dj : M.MemberSubset D J) (fd : fin D) (rate : Enough_d pairs F k.val x D)
    (low : ∀ j, ∀ hj : M.mem j J, Vote_d M F x j → 0 < term Z pf n hj) :
    size Z hw fd ≤ k * total Z pf n dj fd := by
  obtainₛ X,v := ⟪j ∈ D | vote_sat_l(F,x,j)⟫
  obtain ⟨B,pd,db⟩ := rate X v
  obtain ⟨T,strip,tc⟩ := total_spec Z pf n dj fd
  have xt : card X T := by
    let o := (0 : Mesh Z hw).val
    obtainₛ g,fg,read := ⟪j ∈ X ↦ u ∈ T | kpair_sat_l(u,j,o)⟫ using pairs
    case total => exact fun j _ => (pairs).total j o
    case unique => exact fun _ _ _ _ a b => kpair_unique_l M Z.1 a b
    case bound =>
      intro j u h key
      obtain ⟨jd,yes⟩ := (v j).mp h
      have pos := low j (dj j jd) yes
      exact (strip_read Z pf n dj strip u).mpr ⟨j,jd,o,(Mesh.lt_iff _ _).mp pos,key⟩
    exact ⟨g,fg,fun i j u a b =>
      (kpair_injective_l M ((read i u).mp a).2 ((read j u).mp b).2).1⟩
  obtain ⟨u,hu⟩ := tc.2.symm zf pairs
  let K := k.val
  let Y := (total Z pf n dj fd).val
  obtainₛ C,p := ⟪K × Y⟫ using pairs
  have fc := ZF.finite_product_l pairs zf hw k.small (total Z pf n dj fd).small p
  have eq := size_mul (Z := Z) (hw := hw) k.small (total Z pf n dj fd).small p fc
  rw [size_self,size_self] at eq
  rw [← eq]
  exact (size_le fd fc).mpr (CantorMass.trans Z db (CantorMass.product Z pd p
    (CantorMass.refl Z K) (CantorMass.trans Z xt ⟨u,hu.1⟩)))

theoremₛ mean_positive (hw : M.IsOmega w) (tr : Trials_d pairs w J I H)
    (pf : Profile_d pairs w J f) (mr : Mean_d pairs w H f r)
    (n k : Mesh Z hw) (rate : Frequent_d pairs H F k.val x)
    (low : ∀ j, ∀ hj : M.mem j J, Vote_d M F x j → 0 < term Z pf n hj) :
    NonzeroValue_d M r := by
  let u := k*n+1
  have pos := lt_of_le_of_lt (Mesh.nonneg (k*n)) (grows _ Mesh.one_pos)
  have test : Eligible_d pairs w H f u.val (1 : Mesh Z hw).val := by
    refine ⟨(bound_index u 1).mpr (Mesh.one_le pos),?_⟩
    intro i hi
    let m : Mesh Z hw := ⟨i,hi⟩
    obtain ⟨W,wh,ok⟩ := rate
    refine ⟨W,wh,?_⟩
    intro D dw
    obtain ⟨dj,fd,_⟩ := tr.1 D (tr.2.1.1 W wh D dw)
    have l := lower_total Z hw pf n k dj fd (ok D dw) low
    have c := total_cross Z pf n m dj fd
    apply (scaled_iff Z pf u 1 m dj fd).mpr
    rw [one_mul]
    let b := total Z pf m dj fd + size Z hw fd
    calc
      _ ≤ m * (k * total Z pf n dj fd) := mul_le_mul_of_nonneg_left l m.nonneg
      _ = k * (total Z pf n dj fd * m) := by ac_rfl
      _ ≤ k * (b*n) := mul_le_mul_of_nonneg_left c k.nonneg
      _ = k*n*b := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (grows _ Mesh.one_pos).le (Mesh.nonneg _)
  obtain ⟨a,ha,ua⟩ := mr.1.2.2 u.val u.mem
  let b : Mesh Z hw := ⟨a,ha⟩
  have ge := (bound_index b 1).mp ((mr.2 _ _ ua).2 _ test)
  exact ⟨_,_,ua,(pos_iff b).mp (lt_of_lt_of_le Mesh.one_pos ge)⟩

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
