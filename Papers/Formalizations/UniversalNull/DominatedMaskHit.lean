import Formalizations.UniversalNull.LayerCorners
import Formalizations.UniversalNull.ChangeMoments

/-! Old mask codes still cover all clopen tests in the new model. -/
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

    (ba : Cba_d pairs A E o)
    (nt : NamedCharge_d M w D R P A E o t)
    (nu : NamedCharge_d M w D R b A E o u)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
open Samples.Pricing
open Compression Samples.Disintegration RandomInput
variable (nc : NamedCharge_d M w D R b C L c v)
    (ta : TruthDigits_d M w D R b t A B T)
    (tb : TruthDigits_d M w D R b v C B U) (hy : M.mem y C)

variable {Λ Δ : M.Domain} (rand : Full_d pairs w P D R)
    (charge : CellPrice_d pairs w P D B S z σ)
    (covers : CoversClopens_d M w I Λ Δ)
    (read : InterpretsMasks_d pairs w P D I Λ Δ ρ)

include hw alg hx reg onto nt rand charge covers read in
theoremₛ dominated_mask_hit (hd : M.mem d B)
    (bd : ∀ i, M.mem i I → ∀ W, ent i W ρ → ∃ r s c, MaskedMoment_d pairs w D R P B S z σ t x W r ∧
      Meet_d pairs B S W d c ∧ ent c s σ ∧ ValueLE_d M r s)
    {Γ : M.Domain → Prop} (gs : Generic_d M D R D Γ)
    (hit : ∃ p, Γ p ∧ ChargeAt_d M D R P t x p) : ∃ p, Γ p ∧ M.mem p d := by
  obtain_dep ⟨Q,tests,cut⟩ := clopen_tests Z hw rand reg alg
  have neg := negative_clopens Z hw alg reg rand cut
  have od := rand.2.2.1
  have hb := rand.2.1.2.1
  have top := rand.2.2.2.2
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (top _ (gs.proper _ gp).1))
  obtain_dep ⟨H,vh⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
  refine dominated_hit Z hw alg hx od reg enum onto hb top nt charge.1 charge.2.1 tests neg hd ?_ gs e chk inj full vh
    ((charge_hit_truth Z od gs hb e chk x vh).mp hit)
  intro W wq
  obtain ⟨_,X,cx,xw⟩ := (cut _).mp wq
  obtain_dep ⟨a,ai,Y,ay,cy⟩ := covers P rand.2.1.1 X cx
  exact bd a ai W ((read _ ai _).mpr ⟨Y,X,ay,cy,xw⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
