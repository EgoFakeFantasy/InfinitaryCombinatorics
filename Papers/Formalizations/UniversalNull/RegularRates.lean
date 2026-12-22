import Formalizations.UniversalNull.RegularBase
import Formalizations.UniversalNull.SquareChain
import Formalizations.UniversalNull.ClosedEmbedding

/-! Chain state-preserving maps through a dense lower presentation. A reverse projection to the raw forcing need not exist. -/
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
open Forest Insertion Samples BooleanZF Compression Support
open Samples.Pricing
variable (od : Cond_order_d M D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (ou : Cond_order_d M U T U) (hc : M.mem c U) (high : ∀ p, M.mem p U → ent p c T)
    (fl : fn L D U) (reg : Reg_map_d M D V D U T U L) (bc : ent b c L)

include hw od hb top ou hc high fl reg bc in
theoremₛ regular_rates (ag : NamedAgreement_d M D V b t I r)
    (one : UnitName Z od b w t) (two : UnitName Z od b w r)
    (tv : Nmap_d M L t v) (rs : Nmap_d M L r s) {Ξ : M.Domain → Prop}
    (gg : Generic_d M U T U Ξ) (e : M.Domain → (extension_l M zf U T U Ξ).Domain)
    (ce : ∀ x a, Check_d M c x a → Qval_d M U T U Ξ a (e x))
    {K G : (extension_l M zf U T U Ξ).Domain}
    (vk : Qval_d M U T U Ξ v K) (vg : Qval_d M U T U Ξ s G) :
    UnitTable (preserves_zfc_l ou Z gg) (e w) K ∧
    UnitTable (preserves_zfc_l ou Z gg) (e w) G ∧
    Agrees_d (extension_l M zf U T U Ξ) K (e I) G := by
  obtain_dep ⟨x,gx⟩ := gg.inhabited
  have gc := gg.upward _ _ gx hc (high _ (gg.proper _ gx).1)
  obtain_dep ⟨gs,j,cj,ji,full,m,mi,mf,same,vals⟩ :=
    with_regular_base Z od hb ou fl reg bc gg gc e ce
  obtain_dep ⟨H,vh⟩ := name_value_l (R := V) (z := D) (U := Pull_generic_d M L Ξ) ag.1
  obtain_dep ⟨B,vb⟩ := name_value_l (R := V) (z := D) (U := Pull_generic_d M L Ξ) ag.2.1
  have jz := preserves_zfc_l od Z gs
  have oz := preserves_zfc_l ou Z gg
  have hn := image_omega_kp_l j ji full zf (ZF.modelsKP (ZFC.models_zf_l jz)) hw
  rw [← same w,← same I,qval_unique_l vk (vals _ _ _ vh tv),qval_unique_l vg (vals _ _ _ vb rs)]
  exact ⟨transfer_table jz oz m mi mf hn (one _ gs j cj ji full _ vh),
    transfer_table jz oz m mi mf hn (two _ gs j cj ji full _ vb),
    transfer_agreement jz oz m mi mf (read_agreement Z od hb top ag _ gs j cj ji full _ _ vh vb)⟩

include hw od hb top ou hc high fl reg bc in
theoremₛ square_through_regular (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (oa : Cond_order_d M A J A) (ha : M.mem a A) (highA : ∀ p, M.mem p A → ent p a J)
    (ff : fn F U A) (rf : Reg_map_d M U T U A J A F) (ca : ent c a F)
    (first : StateSquare_d M w D V b C S f U T c X R h L I)
    (second : StateSquare_d M w U T c X R h A J a B W j F G)
    (bottom : Composite_d M L F H) (above : Composite_d M I G K) :
    StateSquare_d M w D V b C S f A J a B W j H K := by
  intro t nt
  obtain_dep ⟨v,u,tv,nu,ag⟩ := first t nt
  obtain_dep ⟨s,r,us,nr,agree⟩ := second u nu
  obtain_dep ⟨l,vl⟩ := nmap_exists_l M zf F v
  have nl := nmap_name_l M zf (fun _ _ h => ff.output_mem_of_pairMember h) vl
  have vu : UnitName Z ou c w v := by
    intro Ξ gg e ce _ _ V' val
    obtain_dep ⟨p,gp⟩ := gg.inhabited
    have gc := gg.upward _ _ gp hc (high _ (gg.proper _ gp).1)
    obtain_dep ⟨gs,i,ci,ii,all,m,mi,mf,same,vals⟩ :=
      with_regular_base Z od hb ou fl reg bc gg gc e ce
    obtain_dep ⟨Y,vy⟩ := name_value_l (R := V) (z := D) (U := Pull_generic_d M L Ξ) nt.1
    have ez := preserves_zfc_l od Z gs
    have nat := image_omega_kp_l i ii all zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
    rw [← same w,qval_unique_l val (vals _ _ _ vy tv)]
    exact transfer_table ez (preserves_zfc_l ou Z gg) m mi mf nat
      (named_unit Z od hb top nt _ gs i ci ii all _ vy)
  refine ⟨l,r,nmap_comp_l zf bottom tv vl,nr,force_agreement Z oa ha highA enum onto nl nr.1 ?_⟩
  intro Ω gs e chk inj full Q₁ Q₃ v₁ v₃
  obtain_dep ⟨Q₂,v₂⟩ := name_value_l (R := J) (z := A) (U := Ω) agree.1
  have ez := preserves_zfc_l oa Z gs
  have hn := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  obtain ⟨lu,su,m⟩ := regular_rates Z hw ou hc high oa ha highA ff rf ca ag vu
    (named_unit Z ou hc high nu) vl us gs e chk v₁ v₂
  exact agree_chain ez hn m (read_agreement Z oa ha highA agree _ gs e chk inj full _ _ v₂ v₃)
    (transfer_composite Z ez e inj full above) lu su (named_unit Z oa ha highA nr _ gs e chk inj full _ v₃)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
