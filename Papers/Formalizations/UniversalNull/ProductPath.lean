import Formalizations.UniversalNull.GridMotion
import Formalizations.UniversalNull.StateSquare
import Formalizations.UniversalNull.FlatColumns

/-! The same product path transports states, and its coordinate description intertwines any compatible pair motions. -/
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
open Forest Insertion Samples

variable {ε ζ : M.Domain}
include Z in
theoremₛ equivariant_first (drop : OnFirst_d M D p n) (fnN : fn n D L)
    (ep : Equivariant_d M p α β)
    (src : PairMotion_d M D α γ ε) (dst : PairMotion_d M L β γ ζ) : Equivariant_d M n ε ζ := by
  intro x y u v xy xu yv
  obtain_dep ⟨_,h,a,i,xh,hi,ui⟩ := (drop _ _).mp xu
  obtain_dep ⟨_,k,b,j,yk,kj,vj⟩ := (drop _ _).mp yv
  obtain ⟨hk,ab⟩ := (coord xh yk).mp ((src _ _).mp xy).2.2
  exact (dst _ _).mpr ⟨fnN.output_mem_of_pairMember xu,fnN.output_mem_of_pairMember yv,
    (coord ui vj).mpr ⟨ep _ _ _ _ hk hi kj,ab⟩⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ProductPath_d / productPath_m
    (w H R B J b p P g r m L W D V I N c n F) in M using I₀ :=
  ⟪leftColumn_sat_l(B,g,m,I) ∧ Formula.satisfies_isFunctionFromTo_iff(I,B,L) ∧
    (∀ l, (∀ t i, entry_sat_l(t,i,l) ↔ t ∈ L ∧ ∃ a, kpair_sat_l(t,i,a)) → section_sat_l(L,W,B,J,l,I)) ∧
    leftColumn_sat_l(H,r,m,N) ∧ Formula.satisfies_isFunctionFromTo_iff(N,H,D) ∧
    (∀ k, (∀ x h, entry_sat_l(x,h,k) ↔ x ∈ D ∧ ∃ a, kpair_sat_l(x,h,a)) → section_sat_l(D,V,H,R,k,N)) ∧
    entry_sat_l(b,c,I) ∧ c ∈ L ∧ (∀ i ∈ L, entry_sat_l(i,c,W)) ∧
    Insertion.projection_sat_l(D,V,L,W,n) ∧ section_sat_l(D,V,L,W,n,F) ∧
    onFirst_sat_l(D,p,n) ∧ onFirst_sat_l(L,P,F) ∧
    (∀ h i x t, entry_sat_l(h,i,p) → entry_sat_l(h,x,N) → entry_sat_l(i,t,I) → entry_sat_l(x,t,n)) ∧
    (∀ i h t x, entry_sat_l(i,h,P) → entry_sat_l(i,t,I) → entry_sat_l(h,x,N) → entry_sat_l(t,x,F)) ∧
    stateSquare_sat_l(w,B,J,b,H,R,p,L,W,c,D,V,n,I,N) ∧
    (fa_sat_l(w,B,J,b,H,R,p) → fa_sat_l(w,L,W,c,D,V,n))⟫

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
