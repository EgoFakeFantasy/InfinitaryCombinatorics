import Formalizations.UniversalNull.ConcentratedMean
import Formalizations.UniversalNull.ReversePrice
import Formalizations.UniversalNull.MeanTimes

/-! Compute a rectangle even if a different conull region is needed at each internal mesh. The exceptional voters need not form a null set uniformly in the mesh. -/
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

include hw in
theoremₛ equal_products (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s)
    (ht : UnitReal_d pairs w t) (hu : UnitReal_d pairs w u)
    (left : ProductValue_d pairs w r s t) (right : ProductValue_d pairs w s r u) : ValueEq_d M t u := by
  obtain ⟨c,f⟩ := (product_iff (Z := Z) hr hs ht hw).mp left
  obtain ⟨d,g⟩ := (product_iff (Z := Z) hs hr hu hw).mp right
  apply from_near ht hu (c+d)
  intro n
  rcases n.nonneg.eq_or_lt with zero | pos
  · have a := le_antisymm (le_trans (digit_le ht n) zero.ge) (Mesh.nonneg _)
    have b := le_antisymm (le_trans (digit_le hu n) zero.ge) (Mesh.nonneg _)
    rw [a,b,Near,zero_add]
    exact ⟨Mesh.nonneg _,Mesh.nonneg _⟩
  apply Near.cancel _ pos
  rw [add_mul]
  have b := g n
  rw [mul_comm (digit hs n)] at b
  exact (f n).symm.trans b

include tr ultra pf in
theoremₛ rectangle_mean (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s)
    (mt : Mean_d pairs w H f t) (lim : Limit_d pairs w H F y a) (paid : ValueEq_d M s a)
    (test : ∀ n : Mesh Z hw, ∃ U u v, Limit_d pairs w H F U v ∧ ValueLE_d M u v ∧
      ∃ hu : UnitReal_d pairs w u, n ≤ digit hu n + 1 ∧
      ∀ j, ∀ hj : M.mem j J, Samples.Vote_d M F U j →
        (Samples.Vote_d M F y j → Near (term Z pf n hj) (digit hr n) 1) ∧
        (¬ Samples.Vote_d M F y j → term Z pf n hj = 0)) :
    ProductValue_d pairs w r s t := by
  obtain_dep ⟨g,b,pg,mb,eq,yes,no⟩ := vote_mean Z hw tr ultra lim
  obtain_dep ⟨h,ph,on',off⟩ := vote_amplitude Z hw J F y hr
  obtain_dep ⟨d,md⟩ := mean_exists Z hw tr ph
  have prod : ProductValue_d pairs w r b d := by
    apply mean_times Z pg ph hw tr ultra hr mb md
    intro j hj n
    by_cases v : Samples.Vote_d M F y j
    · rw [yes _ hj v n,on' _ hj v n,mul_comm n]
      exact (Near.refl _).weaken n.nonneg
    rw [no _ hj v n,off _ hj v n,zero_mul,zero_mul]
    exact (Near.refl _).weaken n.nonneg
  have hb := mean_real Z hw tr pg mb
  have hd := mean_real Z hw tr ph md
  have ha := real_limit Z hw tr ultra lim
  have ht := mean_real Z hw tr pf mt
  refine product_congr (Z := Z) hr hb hd hr hs ht hw
    (from_near hr hr (0 : Mesh Z hw) (fun _ => Near.refl _))
    ⟨value_trans Z hb ha hs eq.1 paid.2 hw,value_trans Z hs ha hb paid.1 eq.2 hw⟩ ?_ prod
  apply from_near hd ht (1+(1+1)+(1+1)+1 : Mesh Z hw)
  intro n
  obtain_dep ⟨U,u,v,lu,uv,hu,high,ok⟩ := test n
  have near j (hj : M.mem j J) (good : Samples.Vote_d M F U j) :
      Near (term Z pf n hj) (term Z ph n hj) 1 := by
    by_cases z : Samples.Vote_d M F y j
    · rw [on' _ hj z n]
      exact (ok _ hj good).1 z
    rw [off _ hj z n,(ok _ hj good).2 z]
    exact (Near.refl _).weaken (Mesh.nonneg _)
  exact ⟨concentrated_mean Z hw tr ultra ph pf md mt lu hu uv n 1 high
      (fun j hj vote => (near j hj vote).2),
    concentrated_mean Z hw tr ultra pf ph mt md lu hu uv n 1 high
      (fun j hj vote => (near j hj vote).1)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
