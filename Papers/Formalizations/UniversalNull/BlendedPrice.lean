import Formalizations.UniversalNull.MixRows

/-! A mixture of charges evaluates a bounded name to within eight digit units of its finite threshold sum. -/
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
variable (cuts : DigitCuts_d pairs w B S z T x n.val V)
    (pan : Panel_d pairs B S z J F)
    (col : Column_d pairs w J F T x f)
    (cost : Charge_d pairs w B S z σ)
    (paid : Profile_d pairs w n.val h)
    (read : ∀ i r, ent i r h ↔ ∃ v, ent i v V ∧ ent v r σ)
variable (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (ff : fn F J Q) (family : ∀ j a, ent j a F → Charge_d pairs w B S z a)
    (mix : ∀ v r, ent v r σ → ∃ g s, ChargeRow_d pairs w J F v g ∧
      Mean_d pairs w H g s ∧ ValueEq_d M r s)
    (pf : Profile_d pairs w J f)
    (each : ∀ j a r, ent j a F → ent j r f → Expected_d pairs w B S z a T x r)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate Blended_d / blended_m (w B S z σ T x r) in M using Λ :=
  ⟪unitReal_sat_l(w,r) ∧ ∃ J I H Q F f s, trials_sat_l(w,J,I,H) ∧
    FilterZF.maximal_sat_d(I,H) ∧ Formula.satisfies_isFunctionFromTo_iff(F,J,Q) ∧
    (∀ j a, entry_sat_l(j,a,F) → charge_sat_l(w,B,S,z,a)) ∧
    (∀ v r, entry_sat_l(v,r,σ) → ∃ g s, chargeRow_sat_l(w,J,F,v,g) ∧
      Average.mean_sat_l(w,H,g,s) ∧ valueEq_sat_l(r,s)) ∧
    profile_sat_l(w,J,f) ∧
    (∀ j a r, entry_sat_l(j,a,F) → entry_sat_l(j,r,f) → expected_sat_l(w,B,S,z,a,T,x,r)) ∧
    Average.mean_sat_l(w,H,f,s) ∧ valueEq_sat_l(r,s)⟫

include cuts paid read in
theoremₛ blended_estimate (blend : Blended_d pairs w B S z σ T x r) :
    Near (digit blend.1 n * n) (total Z paid n (fun _ h => h) n.small)
      ((1+(1+(1+(1+(1+1)))+(1+1)))*n) := by
  obtain_dep ⟨J,I,H,Q,F,f,s,tr,ultra,ff,family,mix,pf,each,mr,eq⟩ := blend.2
  obtain_dep ⟨G,R,p,q',flip',means,rows⟩ := mix_rows Z hw n cuts paid read ff family mix
  have mid := interchange Z p n paid tr ultra q' pf flip' means n.small mr n (n+(n+(n+n))) (by
    intro j hj
    obtain_dep ⟨a,ja,co⟩ := rows _ _ (row_entry Z q' hj)
    have e := each _ _ _ ja (voter_entry Z pf hj)
    exact expected_estimate Z hw n cuts (row_profile Z q' hj) co e)
  have l := (close_digit blend.1 (mean_real Z hw tr pf mr) eq n).scale n
  rw [one_mul] at l
  rw [size_self] at mid
  simp only [add_mul,one_mul]
  exact l.trans mid

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
