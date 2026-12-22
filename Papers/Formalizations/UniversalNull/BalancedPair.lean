import Formalizations.UniversalNull.ExpectedSections
import Formalizations.UniversalNull.PanelSwap

/-! Interchange of the two section integrals is independent of the representatives of all three scalar charges. -/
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
open Forest Insertion Samples.Disintegration RandomInput
variable {φ θ χ κ Δ Λ Φ Ψ ψ D₂ V₂ H₂ : M.Domain}
variable (pr : Charge_d pairs w B S z σ)
    (pq : Charge_d pairs w B S z τ)
    (equal : ∀ x r s, ent x r σ → ent x s τ → ValueEq_d M r s)

include hw pr pq equal in
theoremₛ expected_reprice (est : Expected_d pairs w B S z τ X y r) :
    Expected_d pairs w B S z σ X y r := by
  obtain_dep ⟨hr,J,I,N,F,g,s,pan,tr,uf,agree,col,ms,rs⟩ := est
  refine ⟨hr,J,I,N,F,g,s,pan,tr,uf,?_,col,ms,rs⟩
  intro x hx a xa
  obtain_dep ⟨b,_,xb⟩ := pq.1.choose_spec.2.2.2 _ hx
  obtain_dep ⟨d,lim,bd⟩ := agree _ hx _ xb
  exact ⟨d,lim,eq_chain Z hw (pr.2.1 _ _ xa).1 (pq.2.1 _ _ xb).1
    (real_limit Z hw tr uf lim) (equal _ _ _ xa xb) bd⟩

include hw pr pq equal in
theoremₛ integral_reprice (cuts : ∀ n, M.mem n w → ∃ V, DigitCuts_d pairs w B S z X y n V)
    (left : SectionIntegral_d pairs w B S z σ X u) (right : SectionIntegral_d pairs w B S z τ X v)
    (yr : ent y r u) (ys : ent y s v) : ValueEq_d M r s :=
  expected_unique Z hw pr cuts (section_expected Z hw left yr)
    (expected_reprice Z hw pr pq equal (section_expected Z hw right ys))

variable (Λ₀ : kpair_convention_l.Interpretation M) in
set_predicate BalancedPair_d / balancedPair_m (w K H z D V K₂ H₂ D₂ V₂ X X₂ δ s γ)
    in M using Λ₀ :=
  ⟪∃ σ τ φ, charge_sat_l(w,D,V,z,σ) ∧ sectionIntegral_sat_l(w,K,H,z,γ,X,σ) ∧
    charge_sat_l(w,K₂,H₂,z,τ) ∧ marginal_sat_l(δ,τ,σ) ∧
    charge_sat_l(w,D₂,V₂,z,φ) ∧ sectionIntegral_sat_l(w,K₂,H₂,z,τ,X₂,φ) ∧
    marginal_sat_l(s,φ,φ)⟫

include hw in
theoremₛ all_balanced (fd : fn δ K₂ D) (fs : fn s D₂ D₂)
    (cuts : ∀ x, M.mem x D → ∀ n, M.mem n w → ∃ U, DigitCuts_d pairs w K H z X x n U)
    (cuts₂ : ∀ x, M.mem x D₂ → ∀ n, M.mem n w → ∃ U, DigitCuts_d pairs w K₂ H₂ z X₂ x n U)
    (cost : Charge_d pairs w K H z γ)
    (witness : BalancedPair_d pairs w K H z D V K₂ H₂ D₂ V₂ X X₂ δ s γ)
    (p : Charge_d pairs w D V z σ) (q : SectionIntegral_d pairs w K H z γ X σ)
    (r : Charge_d pairs w K₂ H₂ z τ) (a : Marginal_d M δ τ σ)
    (u : Charge_d pairs w D₂ V₂ z φ) (v : SectionIntegral_d pairs w K₂ H₂ z τ X₂ φ) :
    Marginal_d M s φ φ := by
  obtain_dep ⟨σ',τ',φ',p',q',r',a',u',v',symm⟩ := witness
  have mid : ∀ x b c, ent x b τ → ent x c τ' → ValueEq_d M b c := by
    intro x b c xb xc
    obtain_dep ⟨y,hy,xy⟩ := fd.2.2 _ (r.1.choose_spec.2.input_mem_of_pairMember xb)
    obtain_dep ⟨i,_,yi⟩ := p.1.choose_spec.2.2.2 _ hy
    obtain_dep ⟨j,_,yj⟩ := p'.1.choose_spec.2.2.2 _ hy
    have ij := expected_unique Z hw cost (cuts _ hy) (section_expected Z hw q yi)
      (section_expected Z hw q' yj)
    have cj := a' _ _ _ _ xy xc yj
    have hi := (p.2.1 _ _ yi).1
    have hj := (p'.2.1 _ _ yj).1
    have hb := (r.2.1 _ _ xb).1
    exact eq_chain Z hw hb hj (r'.2.1 _ _ xc).1
      (eq_chain Z hw hb hi hj (a _ _ _ _ xy xb yi) ij) ⟨cj.2,cj.1⟩
  intro x y b c xy xb yc
  have hx := fs.input_mem_of_pairMember xy
  have hy := fs.output_mem_of_pairMember xy
  obtain_dep ⟨d,_,xd⟩ := u'.1.choose_spec.2.2.2 _ hx
  obtain_dep ⟨e,_,ye⟩ := u'.1.choose_spec.2.2.2 _ hy
  have bd := integral_reprice Z hw r r' mid (cuts₂ _ hx) v v' xb xd
  have ce := integral_reprice Z hw r r' mid (cuts₂ _ hy) v v' yc ye
  have hb := (u.2.1 _ _ xb).1
  have he := (u'.2.1 _ _ ye).1
  exact eq_chain Z hw hb he (u.2.1 _ _ yc).1
    (eq_chain Z hw hb (u'.2.1 _ _ xd).1 he bd (symm _ _ _ _ xy xd ye)) ⟨ce.2,ce.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
