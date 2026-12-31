import Formalizations.UniversalNull.ChargeDensity
import Formalizations.UniversalNull.CheckedBoolean
import Formalizations.UniversalNull.ChargeKernel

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
variable (op : Cond_order_d M P W P)
    (left : Projection_d pairs C S P W f) (right : Projection_d pairs D V P W g)
    (fan : MovingOver_d pairs w D V b g W G)
    (cover : ChargeCover_d pairs w D V b A R z C W f g N)
    (pool : ∀ u, M.mem u H ↔ ∃ t, M.mem t N ∧ ∃ l, M.mem l G ∧ Nmap_d M l t u)
local_alias "yes" => Accepted M f (projected M P W g Ω)
local_alias "acts" => fan.2.2.1
local_alias "rated" => cover.2.2.1
variable (alg : BooleanZF.Cba_d pairs A R z) (part : PositivePart_d M A R z C S)
    {Y' : (atD Ω).Domain}
    (dst : ∀ v, (atD Ω).mem v Y' ↔ ∃ x, M.mem x C ∧ yes x ∧ e x = v)
local_alias "tn" => interp (ezD gen)
local_alias "newMem" => (atD Ω).mem
local_alias "nen" => Entry_d (atD Ω)

include hw od gen hb top ce inj full op left right fan cover alg part dst

theoremₛ translated_detection :
    ∃ K, Detecting_d tn (e w) (e A) (e R) (e z) Y' K := by
  obtain_dep ⟨H,small,pool⟩ := translated_pool Z hw cover.2.1 fan.2.1
  have names u hu := (translated_charge Z fan cover pool (u := u) hu).1
  obtain_dep ⟨K,sk,read⟩ := evaluated_family Z od gen hb e ce inj full names small
  have charges v (hv : newMem v K) : Charge_d tn (e w) (e A) (e R) (e z) v := by
    obtain_dep ⟨u,hu,uv⟩ := (read _).mp hv
    exact read_charge Z od gen hb top e ce (translated_charge Z fan cover pool hu) uv
  refine ⟨K,?_,sk,charges,?_⟩
  · obtain_dep ⟨t,ht⟩ := cover.1
    obtain_dep ⟨l,hl⟩ := fan.1
    obtain_dep ⟨u,tu⟩ := nmap_exists_l M zf l t
    have hu := (pool _).mpr ⟨t,ht,l,hl,tu⟩
    obtain_dep ⟨v,uv⟩ := name_value_l (R := V) (z := D) (U := Ω) (names u hu)
    exact ⟨v,(read _).mpr ⟨u,hu,uv⟩⟩
  intro y
  have ez := ezD gen
  have hw' := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have fa := (boolean_iff ez).mp (transfer_finite_boolean Z ez e inj full alg)
  constructor
  · intro hy
    obtain_dep ⟨x,hx,ax,rfl⟩ := (dst _).mp hy
    obtain_dep ⟨u,hu,q,hq,qx,hit⟩ := translated_hit Z gen op left right fan cover pool ax
    obtain_dep ⟨v,uv⟩ := name_value_l (R := V) (z := D) (U := Ω) (names u hu)
    have hv := (read _).mpr ⟨u,hu,uv⟩
    obtain_dep ⟨r,qr,pos⟩ := (charge_hit_truth Z od gen hb e ce q uv).mp hit
    have ch := charges _ hv
    obtain_dep ⟨_,_,ff⟩ := ch.1
    obtain_dep ⟨s,_,xs⟩ := ff.2.2 _ ((image_member_l e inj full).mpr ((part.1 _).mp hx).1)
    have le := (image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 _ _ _).mp
      ((part.2 _ _).mp qx).2.2
    exact ⟨v,hv,s,xs,le_positive ez hw' (ch.2.1 _ _ qr).1 (ch.2.1 _ _ xs).1
      (weak_mono ez hw' fa ch qr xs le) pos⟩
  rintro ⟨v,hv,r,yr,pos⟩
  have ch := charges _ hv
  obtain_dep ⟨_,_,ff⟩ := ch.1
  obtain_dep ⟨x,xa,rfl⟩ := (full _ _).mp (ff.input_mem_of_pairMember yr)
  have hx := (part.1 _).mpr ⟨xa,fun eq => by
    obtain_dep ⟨n,k,nk,i,ik⟩ := pos
    exact (ch.2.1 _ _ yr).2.1 (congrArg e eq) _ _ nk _ ik⟩
  obtain_dep ⟨u,hu,uv⟩ := (read _).mp hv
  obtain_dep ⟨p,gp,hit⟩ := (charge_hit_truth Z od gen hb e ce x uv).mpr ⟨r,yr,pos⟩
  exact (dst _).mpr ⟨x,hx,translated_active Z gen left fan cover pool hu hx gp hit,rfl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
