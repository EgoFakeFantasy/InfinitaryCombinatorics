import Formalizations.UniversalNull.LocalPlan
import Formalizations.UniversalNull.MaskedOrder
import Formalizations.UniversalNull.RatePullback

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
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' Q' S' R' : N₁.Domain}
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
open Samples Samples.Pricing
variable (plan : LocalPlan_d pairs w U T C S P O J H D V b A R a f k h F)
    (ou : Cond_order_d M U T U) (oc : Cond_order_d M C S C)
    {Γ : M.Domain → Prop} (gg : Generic_d M U T U Γ)
variable (iso : Miso_over_d (extension_l M zf U T U Γ) N₁ (Gval_d M U T U Γ) (fun p y => e p = y))

include Z' inj full ou oc plan gg iso in
theoremₛ local_survivors (rate : Rating_d pairs w P O K) :
    ∃ Y N, (∀ v, N₁.mem v Y ↔ ∃ x, SurvivesRows M C S H Γ x ∧ e x = v) ∧
      RatedOn_d target (e w) Y (e S) N ∧ Agrees_d N₁ (e K) (e J) N := by
  obtain ⟨od,hb,top,oa,_,roof,pr,km,hm,rows,col,states⟩ := plan
  obtain ⟨fh,map⟩ := (point_map_iff Z oa roof).mp hm
  have low := ((point_map_iff Z od top).mp km).2
  have test := projection_tests Z oa pr map od low rows
  obtain ⟨gen,moved⟩ := low.push_extension_l zf ou od hb top gg
  let Ω := Push_generic_d D V k Γ
  obtain_dep ⟨r,t,ck,nr,ag⟩ := states _ rate
  obtain_dep ⟨Q',L,dst,⟨R',rq,ord,price⟩,keep⟩ :=
    rate_over Z od gen hb top Z' e (moved.symm_l.trans_l iso) nr ck ag
  let h' := e h
  let C' := e C
  obtainₛ Y,cut := ⟪y ∈ C' | ∃ v ∈ Q', entry_sat_l(y,v,h')⟫
  have src v : N₁.mem v Y ↔ ∃ p x, ent p x h ∧ Accepted M f Ω x ∧ e p = v := by
    refine (cut _).trans ⟨?_,?_⟩
    · rintro ⟨_,u,hu,vu⟩
      obtain_dep ⟨p,x,px,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full vu
      obtain_dep ⟨q,_,aq,eq⟩ := (dst _).mp hu
      exact ⟨p,x,px,inj eq ▸ aq,rfl⟩
    rintro ⟨p,x,px,ax,rfl⟩
    exact ⟨(image_member_l e inj full).mpr (fh.input_mem_of_pairMember px),e x,
      (dst _).mpr ⟨x,fh.output_mem_of_pairMember px,ax,rfl⟩,(edge _ _ _).mp px⟩
  have all v := (src v).trans (survivors Z e pr gen map od low gg (fun _ => Iff.rfl) test v).symm
  obtain_dep ⟨S',rs,small⟩ := suborder Z' (image_cond_order_l kp Z'.1 e inj full oc)
    (X := Y) (fun _ hy => ((cut _).mp hy).1)
  obtain_dep ⟨G,dm,law⟩ := live_restriction Z Z' e inj full oa oc pr gen map src dst
    (mask_order Z Z' e inj full rs) (mask_order Z Z' e inj full rq) fh
  obtain_dep ⟨N,nt,same⟩ := pull_rating Z' small ord dm price
  refine ⟨Y,N,all,⟨S',rs,small,nt⟩,?_⟩
  intro p x s px ps
  obtain_dep ⟨i,y,iy,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full px
  obtain_dep ⟨j,z,jz,eq,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full ps
  obtain rfl := inj eq
  obtain_dep ⟨a,ya,ja,ab⟩ := col _ (rated_input Z rate jz) _ iy
  obtain_dep ⟨i₀,gi₀⟩ := gen.inhabited
  have hy := (src _).mpr ⟨y,a,ya,(live_at Z pr ab).mpr
    (gen.upward _ _ gi₀ hb (top _ (gen.proper _ gi₀).1)),rfl⟩
  obtain_dep ⟨v,av,val⟩ := keep _ _ _ ((edge _ _ _).mp ja) ((edge _ _ _).mp jz)
  exact ⟨v,(same _ _ ((law _ _).mpr ⟨hy,(edge _ _ _).mp ya⟩) _).mpr av,val⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
