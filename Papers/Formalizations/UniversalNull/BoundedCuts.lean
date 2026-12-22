import Formalizations.UniversalNull.LocalGap

/-! Two profiles that agree in integral on the generating tests give the bounded probes used for local separation. -/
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
open Forest Insertion Samples.Disintegration RandomInput Compression
variable (alg : Cba_d pairs B S z) (ord : Cond_order_d M D R D)
variable {W₂ α₀ β₀ γ₀ α₁ β₁ γ₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g)
    (pan : Panel_d pairs B S z J F)
    (price : Charge_d pairs w B S z σ)
    (cost : ∀ x r s, ent x r σ → Limit_d pairs w H F x s → ValueEq_d M r s)
local_alias "votes" => Samples.Vote_d M F

include hw tr ultra pf alg pan price cost in
theoremₛ bounded_cuts :
    ∃ W, BoundedSum_d pairs w B S z σ W ∧ ∀ x r, ent x r W → CutMean_d pairs r x f H F J w := by
  obtain_dep ⟨P,W,ff,law⟩ := cut_means Z hw tr pf B F
  have add := cut_additive Z hw tr ultra pf alg pan ff law
  exact ⟨W,⟨add.1,add.2.1,add.2.2,fun x _ => charge_dominated Z hw tr ultra cost price law x⟩,law⟩

include hw alg in
theoremₛ probes_bound (n : Mesh Z hw)
    (data : ∀ a, M.mem a D → ∃ σ J I H F f g, Charge_d pairs w B S z σ ∧ PaysMarks_d M w T a σ ∧
      Trials_d pairs w J I H ∧ FilterZF.Maximal_d (ℳ := M) I H ∧ Panel_d pairs B S z J F ∧
      (∀ y r s, ent y r σ → Limit_d pairs w H F y s → ValueEq_d M r s) ∧
      ∃ pf : Profile_d pairs w J f, ∃ pg : Profile_d pairs w J g,
      (∀ y, M.mem y Q → ∀ r s, CutMean_d pairs r y f H F J w →
        CutMean_d pairs s y g H F J w → ValueEq_d M r s) ∧
      ∀ j, ∀ hj : M.mem j J, Samples.Vote_d M F x j → term Z pf n hj + 1 < term Z pg n hj) :
    ProbesBound Z w B S z T Q D x hw (n+n+n+n+1+1) := by
  intro a ha
  obtain_dep ⟨σ,J,I,H,F,f,g,price,pays,tr,ultra,pan,cost,pf,pg,agree,gap⟩ := data a ha
  obtain_dep ⟨W₀,cf,lf⟩ := bounded_cuts Z hw alg tr ultra pf pan price cost
  obtain_dep ⟨W₁,cg,lg⟩ := bounded_cuts Z hw alg tr ultra pg pan price cost
  refine ⟨σ,W₀,W₁,⟨price,pays,cf,cg,fun y hy r s yr ys =>
    agree _ hy _ _ (lf _ _ yr) (lg _ _ ys)⟩,?_⟩
  intro m r s xr xs close u xu
  have hr := cf.2.1 _ _ xr
  have hs := cg.2.1 _ _ xs
  exact cut_gap_at Z hw tr ultra pf pg cost price xu hr hs (lf _ _ xr) (lg _ _ xs) n m
    ((digit_close_iff Z hw hr hs m).mp close).2 gap

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
