import Formalizations.UniversalNull.OrbitRows
import Formalizations.UniversalNull.TraceRows
import Formalizations.UniversalNull.DirectedPrice
import Formalizations.UniversalNull.MaskedOrder

/-! An extension containing one upper generic prices the old quotient over the fixed algebra, using countably many directed rows. -/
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
open Support
variable (alg : BooleanZF.Cba_d pairs B W z) (act : Action_d pairs B W G A)
    (part : PositivePart_d M B W z C S) (fixedPart : PositivePart_d M A W z D V)
    (pr : Projection_d pairs C S D V f)
    (read : ∀ p i, ent p i f ↔ M.mem p C ∧ Ceiling_d M W A p i)
    {Ξ : M.Domain → Prop} (gg : Generic_d M C S C Ξ)
local_alias "baseGen" => projected M D V f Ξ
local_alias "alive" => Accepted M f baseGen
variable (fnG : fn N w G) (ontoG : ∀ g, M.mem g G → ∃ n, M.mem n w ∧ ent n g N)
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' Q' S' R' : N₁.Domain}
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
open Samples
local_alias "im" => image_member_l e inj full
include inj full
variable {Γ : N₁.Domain}
    (trace : ∀ y, N₁.mem y Γ ↔ ∃ p, Ξ p ∧ e p = y)

include hw alg act part fixedPart pr read gg fnG ontoG trace in
theoremₛ orbit_price
    (dst : ∀ y, N₁.mem y P' ↔ ∃ p, M.mem p C ∧ alive p ∧ e p = y) :
    ∃ S', Restricted_d N₁ P' (e S) S' ∧ Cond_order_d N₁ P' S' P' ∧
      OrderPrice_d target (e w) P' S' := by
  have oc := part_order Z alg (fun _ h => h) part
  obtain_dep ⟨S',res,os⟩ := mask_suborder Z Z' e inj full oc dst
  obtain_dep ⟨H,law⟩ := translated_rows Z Z' e inj full trace w C N
  have hw' := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  refine ⟨S',res,os,directed_price Z' hw' os res (H := H) ?_ ?_ ?_⟩
  · intro y hy
    obtain_dep ⟨p,hp,ap,rfl⟩ := (dst _).mp hy
    obtain_dep ⟨g,hg,x,px,gx⟩ := orbit_hits Z alg act part fixedPart read gg hp ap
    obtain_dep ⟨n,hn,ng⟩ := ontoG _ hg
    exact ⟨e n,(im).mpr hn,(law _ hn _ hp).mpr ⟨g,x,ng,px,gx⟩⟩
  · intro i hi
    obtain_dep ⟨n,hn,rfl⟩ := (full _ _).mp hi
    obtain_dep ⟨g,hg,ng⟩ := fnG.2.2 _ hn
    obtain_dep ⟨x,gx⟩ := gg.inhabited
    obtain_dep ⟨hx,nx⟩ := (part.1 _).mp (gg.proper _ gx).1
    obtain_dep ⟨bij,move⟩ := act.1 _ hg
    have aut := preserve_bottom Z alg bij move
    obtain_dep ⟨p,px⟩ := aut.onto _ hx
    have hp := (part.1 _).mpr ⟨(aut.domain _ _ px).1,fun h => nx ((aut.zero _ _ px).mp h)⟩
    have ap := translated_live Z alg act part fixedPart pr read gg hp hg px gx
    exact ⟨e p,(dst _).mpr ⟨p,hp,ap,rfl⟩,(law _ hn _ hp).mpr ⟨g,x,ng,px,gx⟩⟩
  intro i hi a ha ia b hb ib
  obtain_dep ⟨n,hn,rfl⟩ := (full _ _).mp hi
  obtain_dep ⟨p,hp,_,rfl⟩ := (dst _).mp ha
  obtain_dep ⟨q,hq,_,rfl⟩ := (dst _).mp hb
  obtain_dep ⟨g,y,ng,py,gy⟩ := (law _ hn _ hp).mp ia
  obtain_dep ⟨l,x,nl,qx,gx⟩ := (law _ hn _ hq).mp ib
  obtain rfl := fnG.1.2 _ _ _ ng nl
  obtain_dep ⟨r,hr,ar,⟨v,rv,gv⟩,rp,rq⟩ := orbit_directed Z alg act part fixedPart pr read gg
    (fnG.output_mem_of_pairMember ng) hp py gy hq qx gx
  exact ⟨e r,(dst _).mpr ⟨r,hr,ar,rfl⟩,(law _ hn _ hr).mpr ⟨_,v,ng,rv,gv⟩,
    (edge _ _ _).mp rp,(edge _ _ _).mp rq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
