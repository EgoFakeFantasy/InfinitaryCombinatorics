import Formalizations.UniversalNull.RegularBase
import Formalizations.UniversalNull.MaskedOrder
import Formalizations.UniversalNull.DenseForward
import Formalizations.UniversalNull.LiveRestriction
import Formalizations.UniversalNull.RatePullback
import Formalizations.UniversalNull.StateSquare

/-! Dense upper maps above regular lower maps preserve all specified quotient states. -/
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
open Forest Insertion Samples Samples.Pricing
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (ou : Cond_order_d M U T U) (hc : M.mem c U) (high : ∀ p, M.mem p U → ent p c T)
    (oa : Cond_order_d M A R A) (pg : Projection_d pairs A R U T g)
    (map : Dmap_d C S C A R A h) (fh : fn h C A)
    (fl : fn L D U) (reg : Reg_map_d M D V D U T U L) (bc : ent b c L)
    (edge : ∀ p x i j, ent p x h → ent p i f → ent x j g → ent i j L)

include hw od oc pr hb top ou hc high oa pg map fh fl reg bc edge in
theoremₛ dense_square (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    StateSquare_d M w D V b C S f U T c A R g L h := by
  apply square_by_choice Z enum onto ou pg hc high fl
  intro t v nt tv Ξ gg e chk inj full X' src K vk
  obtain_dep ⟨p,gp⟩ := gg.inhabited
  have gc := gg.upward _ _ gp hc (high _ (gg.proper _ gp).1)
  obtain_dep ⟨gs,j,cj,ji,all,m,mi,mf,same,vals⟩ :=
    with_regular_base Z od hb ou fl reg bc gg gc e chk
  have ez := preserves_zfc_l ou Z gg
  have jz := preserves_zfc_l od Z gs
  obtain_dep ⟨H,vh⟩ := name_value_l (R := V) (z := D) (U := Pull_generic_d M L Ξ) nt.1
  obtain_dep ⟨Y,old,S₀,resY,oy,rate⟩ := name_at Z od gs hb top nt j cj ji all vh
  have raw y : (extension_l M zf U T U Ξ).mem y (m Y) ↔
      ∃ p x, ent p x h ∧ Accepted M g Ξ x ∧ e p = y := by
    rw [mf]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain_dep ⟨p,hp,ap,rfl⟩ := (old _).mp ha
      obtain_dep ⟨x,px,ax⟩ := (dense_accepted Z pr pg fh fl edge Ξ p).mp ⟨hp,ap⟩
      exact ⟨p,x,px,ax,(same p).symm⟩
    rintro ⟨p,x,px,ax,rfl⟩
    obtain_dep ⟨hp,ap⟩ := (dense_accepted Z pr pg fh fl edge Ξ p).mpr ⟨x,px,ax⟩
    exact ⟨j p,(old _).mpr ⟨p,hp,ap,rfl⟩,same p⟩
  have res := transfer_restriction jz ez m mi mf resY
  rw [same S] at res
  obtain_dep ⟨R',resX,ox⟩ := mask_suborder Z ez e inj full oa src
  obtain_dep ⟨G,dm,law⟩ := live_restriction Z ez e inj full oa oc pg gg map raw src
    (mask_order Z ez e inj full res) (mask_order Z ez e inj full resX) fh
  have nat := image_omega_kp_l j ji all zf (ZF.modelsKP (ZFC.models_zf_l jz)) hw
  obtain_dep ⟨J,large,agree⟩ := larger_rating jz nat ez m mi mf oy rate
  have om := image_cond_order_l (ZF.modelsKP (ZFC.models_zf_l jz)) ez.1 m mi mf oy
  obtain_dep ⟨N,new,match'⟩ := push_rating ez om ox dm large
  rw [same w] at new
  rw [qval_unique_l vk (vals _ _ _ vh tv)]
  refine ⟨N,⟨R',resX,ox,new⟩,?_⟩
  intro p x r px pr
  obtain_dep ⟨q,t,qt,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP (ZFC.models_zf_l jz)) ez.1 m mi mf pr
  have hq := (image_member_l m mi mf).mpr (rated_input jz rate qt)
  obtain_dep ⟨s,qs⟩ := rating_total ez om large hq
  exact ⟨s,(match' _ _ ((law _ _).mpr ⟨hq,px⟩) _).mp qs,agree _ _ _ qt qs⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
