import Formalizations.UniversalNull.CheckedRow
import Formalizations.UniversalNull.ChangedReopening

/-! The section table and the Boolean substitution are both ground sets. Only their finite operations are transferred. The conditional state may be selected after a further forcing, for the new full random algebra. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel

open Samples Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh RandomInput
variable (ord : Cond_order_d M B R B)
variable (step : Two_step_d M B R B b A T W C S) (big : Cond_order_d M C S C)
    (reg : Forest.Regular_d M C S D V z) (alg : BooleanZF.Cba_d pairs D V z)
    (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)
variable (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable {Λ k₀ l₀ G₀ h₀ Q₀ Δ d₁ s₂ b₂ : M.Domain}
    (book : ClosedBook_d M w P Λ)
    (rand : Full_d pairs w P N O) (old : Forest.Regular_d M N O I J z)
    (ck₀ : Check_d M b w k₀) (cl₀ : Check_d M b Λ l₀)
    (tab : CoreTable_d pairs w P N I B R b k₀ t l₀ C G₀)
    (ff₀ : fn h₀ I D)
    (map₀ : ∀ a Y, ent a Y h₀ ↔ M.mem a I ∧ EventClosure_d M C S G₀ a Y)
    (ba : BooleanZF.Cba_d pairs K H z)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q₀ X)
    (ground : BooleanZF.Cba_d pairs I J z) (data : CellPrice_d pairs w P N I J z g)
    (enum : Nat → M.Domain) (surj : Function.Surjective enum)
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
variable {χ : M.Domain} (code : MaskBook_d pairs w P N I Δ)
    (inc : Inclusion_d pairs I J z D V z h₀)
    (hom : BooleanZF.Bh_d pairs D V z D V z χ)
    (keep : ∀ x y, ent x y F → ent y y χ)

attribute [local simp] ck_force_at_closed_l

variable (M : Structure.{u}) in
set_predicate ChangePersists_d / changePersists_m (w K H z D V F I J h g Λ Δ X χ E S b) in M :=
  ⟪checkedRow_sat_l[⟨changedReopening_m,changedReopening_m_freeClosed⟩]
    (rowₛ[w,K,H,z,D,V,F,I,J,h,g,Λ,Δ,X,χ],E,S,b)⟫

include Z hw py ord step big reg alg top names pr coord base emb book rand old ck₀ cl₀ tab ff₀ map₀
  ba table ground data surj code inc hom keep in
theoremₛ force_change
    (od : Cond_order_d M d₁ s₂ d₁) (hb : M.mem b₂ d₁) :
    ChangePersists_d M w K H z D V F I J h₀ g Λ Δ X χ d₁ s₂ b₂ := by
  apply force_checked_row Z od hb enum surj changedReopening_m_freeClosed
  intro Ω gs e inj full η eq
  obtain_dep ⟨seq,onto⟩ := extension_countable_l zf (B := d₁) (R := s₂) (z := d₁) (G := Ω) enum surj
  have zz := preserves_zfc_l od Z gs
  have ex := reopening Z hw py zz e inj full ord step big reg alg top names seq onto pr coord base emb
    book rand old ck₀ cl₀ tab ff₀ map₀ ba table ground data enum surj code
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
  have fixed : ∀ x y, Entry_d _ x y (e F) → Entry_d _ y y (e χ) := by
    intro x y xy
    obtain_dep ⟨x,y,fxy,rfl,rfl⟩ := image_entry_pull_l kp zz.1 e inj full xy
    exact (image_entry_iff_l e inj full (KP.exists_pair kp) zz.1 _ _ _).mp (keep _ _ fxy)
  have new := changed_reopening zz nat seq onto ex
    ((boolean_iff zz).mp (transfer_finite_boolean Z zz e inj full alg))
    ((boolean_iff zz).mp (transfer_finite_boolean Z zz e inj full ground))
    (transfer_inclusion Z zz e inj full inc) (check_hom Z zz e inj full hom) fixed
  apply (changedReopening_sat_l (ip zz) zz.1 (ZFC.models_zf_l zz) η).mpr
  rcases η with ⟨v,free⟩
  dsimp only at eq ⊢
  subst v
  exact new

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
