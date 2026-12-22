import Formalizations.UniversalNull.ClopenTests
import Formalizations.UniversalNull.RandomPrincipal
import Formalizations.UniversalNull.Reopening
import Formalizations.UniversalNull.CheckedRow

/-! In every further forcing extension each clopen is the closed-core reinterpretation of an event in the old mask book. -/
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
open Forest Insertion RandomInput Compression BooleanZF Birth Samples Samples.Disintegration
variable (rand : Full_d pairs w P D R) (reg : Forest.Regular_d M D R B S z)
    (alg : Cba_d pairs B S z)
local_alias "bor" => Borel_d pairs w P
local_alias "rep" => RandomInput.Represents_d pairs w P D
local_alias "cl" => Clopen_d M w P
variable (old : Old_d pairs B S z H)
    (containsClopens : ∀ X, cl X → ∀ x, M.mem x B → rep X x → M.mem x H)
open YesMetaZFC.SetTheory.InnerModel
variable {Λ Δ χ : M.Domain}
    (book : ClosedBook_d M w P Λ) (code : MaskBook_d pairs w P D B Δ)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)

variable (M : Structure.{u}) in
set_predicate CoversClopens_d / coversClopens_m (w B Λ Δ) bound in M :=
  ⟪∀ P, Formula.satisfies_isPowerSet_iff(P,w) → ∀ X, CantorMass.clopen_sat_l(w,P,X) →
    ∃ a ∈ B, ∃ Y, entry_sat_l(a,Y,Δ) ∧ cores_sat_l(w,P,Λ,Y,X)⟫

include Z hw py rand reg book code in
theoremₛ covers_after {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v) :
    CoversClopens_d N₀ (ι w) (ι B) (ι Λ) (ι Δ) := by
  intro P' py' X' cx
  have nat := image_omega_kp_l ι inj all zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  have dense := ((checked_law Z Z' ι inj all hw py).2 P' py').1
  obtain_dep ⟨Y,cy,ty⟩ := old_clopen Z Z' ι inj all hw nat py py' cx
  have my := meas_open Z hw py (open_of_clopen cy)
  obtain_dep ⟨a,op,ya⟩ := event_of_meas Z hw rand my
  have ab := (reg.1 _).mpr op
  have mem {a b} : N₀.mem (ι a) (ι b) ↔ M.mem a b := image_member_l ι inj all
  refine ⟨ι a,mem.mpr ab,ι Y,(image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1 _ _ _).mp
    ((code _ _).mpr ⟨ab,my,ya⟩),closed_expansion (mem.mpr ((book _).mpr (clopen_closed cy))) ?_⟩
  apply expand_unique Z' nat dense cx
  intro y
  constructor
  · intro hy
    obtain ⟨v,hv,rfl⟩ := (all _ _).mp hy
    exact ⟨mem.mpr (cy.1 _ hv),(ty v (cy.1 _ hv)).mpr hv⟩
  rintro ⟨yp,yx⟩
  obtain ⟨v,hv,rfl⟩ := (all _ _).mp yp
  exact mem.mpr ((ty v hv).mp yx)

attribute [local simp] ck_force_at_closed_l

variable (M : Structure.{u}) in
set_predicate FutureClopens_d / futureClopens_m (w B Λ Δ) in M :=
  ⟪∀ A V a, cond_order_sat_l(A,V,A) → a ∈ A →
    checkedRow_sat_l[⟨coversClopens_m,coversClopens_m_freeClosed⟩] (rowₛ[w,B,Λ,Δ],A,V,a)⟫

include Z hw py rand reg book code onto in
theoremₛ future_clopens : FutureClopens_d M w B Λ Δ := by
  intro A V a od ha
  apply force_checked_row Z od ha enum onto coversClopens_m_freeClosed
  intro Ω gs e inj full η eq
  have zz := preserves_zfc_l od Z gs
  apply (coversClopens_sat_l _ zz.1 η).mpr
  rcases η with ⟨v,free⟩
  dsimp only at eq ⊢
  subst v
  exact covers_after Z hw py rand reg book code zz e inj full

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
