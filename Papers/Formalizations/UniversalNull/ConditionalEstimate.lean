import Formalizations.UniversalNull.ConditionalRows
import Formalizations.UniversalNull.MeanComparison
import Formalizations.UniversalNull.ChangedInput

/-! Averaging the value computed in the forcing extension agrees with pricing every old threshold under the integrated charge. -/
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
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

open Forest Insertion Samples.Disintegration
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
    (st : State_d pairs B S z U)
    (fv : fn V n.val A) (pg : Profile_d pairs w n.val g)
    (read : ∀ i, M.mem i n.val → ∀ v r, ent i v V → ent i r g → Reading_d pairs w T U v r)
    (truth : TruthDigits_d M w D R b t A B T)
    (nt : NamedCharge_d M w D R b A E o t)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
variable (cuts : DigitCuts_d pairs w A E o X x n.val V)
    (pan : Panel_d pairs B S z J F)
    (paid : Profile_d pairs w n.val h)
    (co : ∀ i r, ent i r h ↔ ∃ v, ent i v V ∧ ent v r σ)
    (mix : ∀ v r, ent v r σ → ∃ q s, Column_d pairs w J F T v q ∧
      Mean_d pairs w H q s ∧ ValueEq_d M r s)
variable (integral : ConditionalValue Z ord b t w A E o X x Q y)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (price : Charge_d pairs w A E o σ)
    (avail : ∀ n, M.mem n w → ∃ V, DigitCuts_d pairs w A E o X x n V)
    (direct : Expected_d pairs w A E o σ X x s)

include reg onto hb top nt truth cuts pan paid co mix integral ultra in
theoremₛ conditional_estimate (col : Column_d pairs w J F Q y f)
    (mr : Mean_d pairs w H f r) :
    Near (digit (mean_real Z hw tr col.1 mr) n * n) (total Z paid n (fun _ h => h) n.small)
      ((1+(1+(1+(1+1)))+(1+1))*n) := by
  obtain_dep ⟨G,L,p,q,flip',means,rows⟩ := conditional_rows Z hw n cuts paid co mix
  have mid := interchange Z p n paid tr ultra q col.1 flip' means n.small mr n (n+(n+(n+n))) (by
    intro j hj
    obtain_dep ⟨_,_,ff,states⟩ := pan
    obtain_dep ⟨U,_,ju⟩ := ff.2.2 _ hj
    have read := rows _ hj _ _ ju (row_entry Z q hj)
    exact conditional_voter Z hw n ord reg enum onto hb top (states _ _ ju)
      (row_profile Z q hj) read truth nt cuts integral (reading_at Z col hj ju))
  rw [size_self] at mid
  simpa only [add_mul,one_mul] using mid

include hw reg onto hb top nt truth pan mix integral tr ultra price avail direct in
theoremₛ conditional_identity (col : Column_d pairs w J F Q y f)
    (mr : Mean_d pairs w H f r) : ValueEq_d M r s := by
  apply compare_means Z hw (mean_real Z hw tr col.1 mr) direct.1
    (1+(1+(1+(1+1)))+(1+1)) (1+(1+(1+1)))
  intro n
  obtain_dep ⟨V,cuts⟩ := avail _ n.mem
  obtain_dep ⟨h,pr,co⟩ := cut_profile Z hw n cuts price
  refine ⟨h,h,pr,pr,?_,?_,?_⟩
  · exact conditional_estimate Z hw n ord reg enum onto hb top truth nt cuts pan pr co
      mix integral tr ultra col mr
  · simpa only [add_mul,one_mul] using expected_estimate Z hw n cuts pr co direct
  intro i hi a b ia ib
  have ea : a = atVoter Z pr hi := (pr i hi).choose_spec.2.2 a ia
  have eb : b = atVoter Z pr hi := (pr i hi).choose_spec.2.2 b ib
  subst a b
  exact same_digit_value Z (voter_real Z pr hi)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
