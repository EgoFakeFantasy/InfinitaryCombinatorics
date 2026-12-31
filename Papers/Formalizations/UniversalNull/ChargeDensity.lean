import Formalizations.UniversalNull.ChargeFamily
import Formalizations.UniversalNull.TwinProjection

/-! A charge need only detect an event on one possible condition. Lifting a refinement and moving its witness gives a dense set below each compatible projection. -/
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
open Samples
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

include fan cover pool

theoremₛ translated_charge (hu : M.mem u H) : NamedCharge_d M w D V b A R z u := by
  obtain_dep ⟨t,ht,l,hl,m⟩ := (pool _).mp hu
  obtain ⟨aut,fix,_⟩ := acts _ hl
  exact motion_charge Z aut fix (rated _ ht) m

include left gen in
theoremₛ translated_active (hu : M.mem u H) (hx : M.mem x C)
    (gp : Ω p) (pos : ChargeAt_d M D V b u x p) : yes x := by
  obtain_dep ⟨t,ht,l,hl,m⟩ := (pool _).mp hu
  obtain ⟨aut,fix,invar⟩ := acts _ hl
  obtain_dep ⟨q,qp⟩ := aut.onto _ (gen.proper _ gp).1
  have yes' := (motion_hit Z aut fix m (rated _ ht).1 qp).mpr pos
  obtain_dep ⟨i,j,xi,qj,ji⟩ := cover.2.2.2.1 _ ht _ hx _ (aut.domain _ _ qp).1 yes'
  exact ⟨i,xi,left.1.output_mem_of_pairMember xi,p,j,gp,invar _ _ _ qp qj,ji⟩

include op left right gen in
theoremₛ translated_hit (ax : yes x) :
    ∃ u, M.mem u H ∧ ∃ y, M.mem y C ∧ ent y x S ∧ ∃ p, Ω p ∧ ChargeAt_d M D V b u y p := by
  obtain_dep ⟨i,xi,hi,a,k,ga,ak,ki⟩ := ax
  obtainₛ E,cut := ⟪v ∈ D | ∃ u ∈ H, ∃ y ∈ C, entry_sat_l(y,x,S) ∧
    ∃ p ∈ D, entry_sat_l(v,p,V) ∧ chargeAt_sat_l(D,V,b,u,y,p)⟫
  obtain_dep ⟨v,gv,ve⟩ := gen.meets a ga E (by
    intro q qa
    obtain_dep ⟨j,hj,qj⟩ := right.1.2.2 _ qa.1
    have jk := right.2.2.1 _ _ _ _ qj ak qa.2.2
    have ji := op.trans _ _ _ hj (right.1.output_mem_of_pairMember ak) hi jk ki
    obtain_dep ⟨y,hy,yx,yj⟩ := left.2.2.2 _ _ xi _ hj ji
    obtain_dep ⟨t,ht,r,hr,hit⟩ := cover.2.2.2.2 _ hy
    obtain_dep ⟨_,s,yj',rs,sj⟩ := cover.2.2.2.1 _ ht _ hy _ hr hit
    obtain rfl := left.1.1.2 _ _ _ yj yj'
    obtain_dep ⟨l,hl,p,rp,v,vq,vp⟩ := fan.2.2.2 _ _ _ _ rs qj sj
    obtain ⟨aut,fix,_⟩ := acts _ hl
    obtain_dep ⟨u,m⟩ := nmap_exists_l M zf l t
    have hu := (pool _).mpr ⟨t,ht,l,hl,m⟩
    have pos := (motion_hit Z aut fix m (rated _ ht).1 rp).mp hit
    exact ⟨v,vq,(cut _).mpr ⟨vq.1,u,hu,y,hy,yx,p,(aut.domain _ _ rp).2,vp,pos⟩⟩)
  obtain_dep ⟨_,u,hu,y,hy,yx,p,hp,vp,pos⟩ := (cut _).mp ve
  exact ⟨u,hu,y,hy,yx,p,gen.upward _ _ gv hp vp,pos⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
