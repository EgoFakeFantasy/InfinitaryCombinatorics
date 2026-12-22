import Formalizations.UniversalNull.ChooseAverage
import Formalizations.UniversalNull.ChargeTruth

/-! The averaged name respects generic truth over the common base and preserves every projected positive event. -/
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
open Support Birth
variable {W₀' W₁' Λ Φ Ψ Δ Θ z₀ z₁ : M.Domain}
variable (e : M.Domain → (atD Ω).Domain) (ce : chkD Ω e)
    (inj : Function.Injective e)
    (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
variable (hc : M.mem c C) (high : ∀ p, M.mem p C → ent p c S)
    (nt : NamedCharge_d M w C S c A R z t)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (fa : Fa_d pairs w D V b C S f)
local_alias "ez" => preserves_zfc_l od Z gen
local_alias "en" => Entry_d (atD Ω)
variable (base : BooleanZF.Cba_d pairs B L o) (pos : PositivePart_d M B L o D V)
    (sct : Section_d pairs D V P W g K) (sec : Section_d pairs C S D V f J)
    (ia : ∀ i x, ent i x I → M.mem x A) (co : Composite_d M K J F)
    (truth : TruthOn_d M C S c I F t)

include hw od oc pr hb top hc high nt onto fa base pos sct sec ia co truth in
theoremₛ average_over :
    ∃ u, NamedCharge_d M w D V b A R z u ∧ TruthOn_d M D V b I K u ∧
      ∀ x, M.mem x A → ∀ p d, ent p d f → ChargeAt_d M C S c t x p →
        ChargeAt_d M D V b u x d := by
  obtain_dep ⟨u,nu,read⟩ := choose_average Z hw od oc pr hb top hc high nt enum onto fa
  refine ⟨u,nu,truth_on Z od hb top base pos sct nu enum onto ?_,?_⟩
  · intro Ω gs e chk inj full v vu i x y ix iy hit
    obtain_dep ⟨p,hp,⟨d,pd,gd⟩,px⟩ := (read Ω gs e chk inj full v vu x (ia _ _ ix)).mp hit
    have hy := sct.1.output_mem_of_pairMember iy
    obtain_dep ⟨q,_,yq⟩ := sec.1.2.2 _ hy
    have pq := truth i x q ix ((co _ _).mpr ⟨y,iy,yq⟩) p hp px
    exact gs.upward _ _ gd hy ((sec.2.2 _ _ _ _ pd yq).mp pq)
  intro x hx p d pd px
  apply (must_hit Z od hb top enum onto nu.1 (pr.1.output_mem_of_pairMember pd)).mpr
  intro Ω gs gd e chk inj full v vu
  exact (read Ω gs e chk inj full v vu x hx).mpr
    ⟨p,pr.1.input_mem_of_pairMember pd,⟨d,pd,gd⟩,px⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
