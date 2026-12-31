import Formalizations.UniversalNull.CheckCharge
import Formalizations.UniversalNull.CheckedPrice
import Formalizations.UniversalNull.SectionExtension
import Formalizations.UniversalNull.ForceCharge

/-! Transport both the state and the event of a positive value through an arbitrary projection with a section. -/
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
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    {Ξ : M.Domain → Prop} (gg : Generic_d M C S C Ξ)
local_alias "atD" => extension_l M zf D V D
local_alias "atC" => extension_l M zf C S C
variable (sec : Section_d pairs C S D V f L)
local_alias "Ω₀" => projected M D V f Ξ
local_alias "smallExt" => atD (projected M D V f Ξ)
local_alias "largeExt" => atC Ξ
variable (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
open Samples
variable (nt : NamedCharge_d M w D V b A R z t) (tv : Nmap_d M L t v)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "zC" => preserves_zfc_l oc Z
local_alias "valC" => Qval_d M C S C
local_alias "kint" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

include hw od oc pr hb top gg sec hc high nt tv in
theoremₛ mapped_state_value (e : M.Domain → (atC Ξ).Domain)
    (ce : ∀ x s, Check_d M c x s → valC Ξ s (e x)) {K : (atC Ξ).Domain} (vk : valC Ξ v K) :
    Charge_d (kint (zC gg)) (e w) (e A) (e R) (e z) K ∧
      ∀ x, ChargeHit_d (atC Ξ) K (e x) ↔ ∃ p, Ω₀ p ∧ ChargeAt_d M D V b t x p := by
  obtain_dep ⟨x,gx⟩ := gg.inhabited
  have gc := gg.upward _ _ gx hc (high _ (gg.proper _ gx).1)
  have gs := project_generic Z od pr gg
  obtain_dep ⟨j,cj,ji,full,m,mi,mf,same,vals⟩ :=
    section_extension Z od oc pr hb top gg sec gc e ce
  obtain_dep ⟨H,vh⟩ := name_value_l (R := V) (z := D) (U := Ω₀) nt.1
  have jz := preserves_zfc_l od Z gs
  have hn := image_omega_kp_l j ji full zf (ZF.modelsKP (ZFC.models_zf_l jz)) hw
  rw [qval_unique_l vk (vals _ _ _ vh tv)]
  refine ⟨?_,?_⟩
  · rw [← same w,← same A,← same R,← same z]
    exact transfer_charge jz (zC gg) m mi mf hn (read_charge Z od gs hb top j cj nt vh)
  intro a
  rw [← same a]
  exact (transfer_hit jz (zC gg) m mi mf).symm.trans (charge_hit_truth Z od gs hb j cj a vh).symm

include hw od oc pr hb top sec hc high nt tv onto in
theoremₛ mapped_state : NamedCharge_d M w C S c A R z v := by
  apply force_charge Z oc hc high enum onto (nmap_name_l M zf (fun _ _ h => sec.1.output_mem_of_pairMember h) tv)
  intro Ξ gg e ce _ _ K vk
  exact (mapped_state_value Z hw od oc pr hb top gg sec hc high nt tv e ce vk).1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
