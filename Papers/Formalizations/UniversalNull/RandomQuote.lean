import Formalizations.UniversalNull.RatingOnOpens
import Formalizations.UniversalNull.RandomFibre
import Formalizations.UniversalNull.ChooseRating

/-! A single name for the conditional charge in the common random extension, matching the entire old table. -/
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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
variable (reg : Regular_d M D V B T z) (alg : BooleanZF.Cba_d pairs B T z)
    (pos : ∀ x, M.mem x U ↔ M.mem x B ∧ x ≠ z) (ord : Cond_order_d M U T U)
    {Ξ : M.Domain → Prop} (gg : Generic_d M U T U Ξ)
variable (big : BooleanZF.Cba_d pairs A R z) (hom : BooleanZF.Cbh_d pairs B T z A R z L)
    (raw : ∀ p, M.mem p C ↔ M.mem p A ∧ p ≠ z) (pg : Projection_d pairs C R U T g)
    (adj : ∀ p x, ent p x g ↔ M.mem p C ∧ BooleanZF.Badj_d pairs B T A R L p x)
open Samples.Disintegration Samples.Mesh RandomInput
variable (left : BooleanZF.Cbh_d pairs K J z A R z F)
    (mono : ∀ X Y y, ent X y F → ent Y y F → X = Y)
    (rect : PositiveRect_d pairs A R z F L)

include od hb top reg alg pos ord big hom raw pg adj left mono rect in
theoremₛ random_quote (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hc : M.mem c U) (high : ∀ u, M.mem u U → ent u c T)
    (base : Regular_d M X S K J z) (old : BooleanZF.Cba_d pairs K J z)
    (col : ∀ a y, ent a y I → ∃ Y, Rpr_d X S X a Y ∧ ent Y y F)
    (couple : ∀ σ, Probability_d pairs w K J z σ →
      ∃ Q, FirstGraph_d M F σ Q ∧ ForcesCoupled_d M D V b w B A R z L Q)
    (rate : Rating_d pairs w X S H) :
    ∃ t u, Check_d M c H t ∧ NamedRate_d M w U T c C R g u ∧ NamedAgreement_d M U T c t I u := by
  obtain_dep ⟨σ,ps,matchσ⟩ := rate_on_opens Z base old rate
  obtain_dep ⟨Q,fst,fc⟩ := couple _ ps
  obtain_dep ⟨t,ct,nt,_⟩ := zf_check_l M zf hc H
  suffices CanExtend Z ord w c C R g t I by
    obtain_dep ⟨u,nu,agree⟩ := choose_rating Z ord pg hc high enum onto nt this
    exact ⟨t,u,ct,nu,agree⟩
  intro Ξ gg e chk inj full Q' src H' vh
  have ez := preserves_zfc_l ord Z gg
  obtain_dep ⟨p,gp⟩ := gg.inhabited
  have gc := gg.upward _ _ gp hc (high _ (gg.proper _ gp).1)
  obtain_dep ⟨K',pay,quotes⟩ := random_fibre Z od hb top reg alg pos ord gg big hom raw pg adj
    left mono rect gc fc fst e chk inj full src
  refine ⟨K',pay,?_⟩
  rw [qval_unique_l vh (chk _ _ ct)]
  intro a y r ay ar
  obtain_dep ⟨i,j,ij,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e inj full ay
  obtain_dep ⟨k,s,ks,eq,rfl⟩ := image_entry_pull_l kp ez.1 e inj full ar
  obtain rfl := inj eq
  obtain_dep ⟨Y,pr,yj⟩ := col _ _ ij
  exact quotes _ _ _ yj (fun eq => base.2.1 _ (eq ▸ pr.2.1)) ((matchσ _ _ _ pr).mp ks)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
