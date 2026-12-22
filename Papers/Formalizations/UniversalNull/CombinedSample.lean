import Formalizations.UniversalNull.SamplerDensity
import Formalizations.UniversalNull.PointMatrix
import Formalizations.UniversalNull.CombinedTrace

/-! Combine sampling, the null trace, escape and domination in the same
generic extension. The remaining input is a system of actual labelled stages
with its prices, marks and sampler insertions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
variable {M : Structure.{1}} (Z : M.Models ZFC)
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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen
open InfinitaryCombinatorics.Forcing.Boolean
open InfinitaryCombinatorics.CountableSupport.Values
variable (sa : Ground.Level_d pairs w a) (sk : Ground.Level_d pairs a k)
    (sc : Ground.Level_d pairs k c) (cc : Ccc_d M pairs k B R B)
    (size : ∀ e, M.mem e D → card e a) (large : card B c)
    (height : fn h D c) (high : ArbitraryHigh_d M w c D R S h)
    (top : ∀ p, M.mem p B → ent p b R)
open RandomInput
variable (bk : Book_d M w P T) (hj : M.mem j w) (hr : M.mem r w) (sr : M.SuccessorOf r j)
    (install : ∀ H, MatrixDown M w c B R H → MatrixApart_d M w c B R H →
      Installs Z B R D S b H w T j c prep.sys.order)

include py prep sa sk sc cc size large height high top bk hj hr sr install

include gen gb chk full inj in
theoremₛ combined_sample (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {Q : (target).Domain} (power : (target).IsPowerSetOf Q (ι w)) :
    SampleHits_d (pairing ez) (ι w) Q (ι k) := by
  intro X sub big
  obtain_dep ⟨H,low,diff,F,ff,inside,read⟩ :=
    point_matrix Z prep gen gb ι chk full inj sa sk sc cc size large height high top enum onto power sub big
  obtain_dep ⟨G,gs,_⟩ := Generic_d.value_set_l zf prep.sys.order gen ι
    (fun x => (gval_check_map_l prep.sys.order zf gen gb ι chk x (ι x)).mpr rfl)
  have sampler := sampler_density Z py prep gen gb ι chk gs enum onto top bk (install H low diff)
  have succ := (every_window Z prep gen gb ι chk full inj sa sk sc cc size large height high power).1
  exact matrix_sample Z prep.omega py ez ι inj full gs bk hj hr sr power succ ff inside read sampler

theoremₛ combined_witness (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b B) (prices : Priced_d pairs w D R) (marks : TraceMarks_d pairs w a k T D R S) :
    Witness_d (M := M) configuration := by
  refine ⟨B,R,b,prep.sys.order,hb,?_⟩
  intro p hp ne
  apply forces_countable_l prep.sys.order zf enum onto configuration.formula
    configuration.freeClosed _ (fun i => Fin.elim0 i) hp ne
  intro Γ γ gp η _
  have bt := γ.upward p b gp hb (top _ hp)
  obtain_dep ⟨u,check,all,one⟩ := check_map_l prep.sys.order zf γ bt
  have nz := preserves_zfc_l prep.sys.order Z γ
  obtain_dep ⟨Q,powQ⟩ := ZF.exists_powerSet (ZFC.models_zf_l nz) (u w)
  have ik := show M.IsInfiniteCardinal pairs w k from
    ⟨sk.1.1,CantorMass.trans Z prep.inf.2 (inc Z (sk.1.1.1.transitive.memberSubset sk.1.2.1))⟩
  have dom := dominates_high Z prep γ bt u check all one ik sc.1 cc height high
  have tr := combined_trace Z py prep γ bt u check all one ik cc bk marks powQ
  have sample := combined_sample Z py prep γ bt u check all one sa sk sc cc size large height high
    top bk hj hr sr install enum onto powQ
  have results := combined_endgame Z prep γ bt u check all one enum onto sa sk sc cc size large
    prices powQ tr sample dom
  exact (configuration_sat_l (pairing nz) nz.1 η).mpr (endgame_tests nz results)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
