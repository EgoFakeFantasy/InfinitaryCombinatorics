import Formalizations.UniversalNull.FactorPoint
import Formalizations.UniversalNull.CompletionPull
import Formalizations.UniversalNull.RandomClopens

/-! Read the sampled point directly from the Boolean clopen map.
No choice of representatives in the extension occurs in the formula. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z
open RandomInput Guardrail.Prediction
variable {o ξ η θ r₀ r₁ a₀ a₁ : M.Domain}
local_alias "low" => Below_d M D V D
local_alias "full" => M.IsPowerSetOf
variable (hw : M.IsOmega w) (py : full P w)
    (src : Cond_order_d M T R T) (hb : M.mem b T)
    (sys : System_d pairs w P X T R b D V)
    (ord : Cond_order_d M D V D) (top : ∀ p, M.mem p D → ent p d V)
    (names : FactorNames_d M D V A J j) (pool : Name_pool_d M D A j W)
    (step : Two_step_d M D V D d A J W C S) (dst : Cond_order_d M C S C)
    (ck : Check_d M d w K)
variable {Ψ : M.Domain → Prop} (gen : Generic_d M C S C Ψ)
local_alias "first" => First_generic_d M D V Ψ
local_alias "E₁" => extension_l M zf D V D (First_generic_d M D V Ψ)
local_alias "E₂" => extension_l M zf C S C Ψ
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
local_alias "A₂" => fun Y => M.mem Y B ∧ ∃ x, Ψ x ∧ M.mem x Y
local_alias "E₃" => extension_l M zf B O z (fun Y => M.mem Y B ∧ ∃ x, Ψ x ∧ M.mem x Y)
local_alias "second" => Second_generic_d M zf D V D (First_generic_d M D V Ψ) Ψ

variable (M : Structure.{u}) in
set_predicate EventPoint_d / eventPoint_m (G w L y) in M :=
  ⟪y ⊆ w ∧ ∀ U E, entry_sat_l(U,E,L) → E ∈ G → inTree_sat_l(w,U,y)⟫

variable (reg : Regular_d M C S B O z)
    (ev : Evaluates_d M w P D V d A C B K L)
    {G' : N₁.Domain} (gs : ∀ v, N₁.mem v G' ↔ ∃ Y, A₂ Y ∧ ι Y = v)

include Z reg dst gen in
theoremₛ event_hit (val : Event_d M D V A C B K u E) (hit : ∃ x, Ψ x ∧ M.mem x E) :
    ∃ x p s, Ψ x ∧ KPair_d M x p s ∧ Rect_d M D V A K u p s := by
  obtain_dep ⟨c,gc⟩ := gen.inhabited
  have hc := (gen.proper c gc).1
  obtainₛ H,_rel,law := ⟪a,x ∈ C | ∃ p s, kpair_sat_l(x,p,s) ∧ rect_sat_l(D,V,A,K,u,p,s)⟫ using pairs
  obtain_dep ⟨Y,op,cl⟩ := event_closure Z dst H c
  have sub := val.2.2 Y ((reg.1 Y).mpr op) (fun x hx p s xp rect =>
    occurrence_mem dst cl hx ((law c x).mpr ⟨hc,hx,p,s,xp,rect⟩))
  obtain_dep ⟨x,gx,xe⟩ := hit
  obtain_dep ⟨a,ga,ca⟩ := (occurrence_hit Z dst cl gen).mp ⟨x,gx,sub x xe⟩
  obtain_dep ⟨_,_,p,s,ap,rect⟩ := (law c a).mp ca
  exact ⟨a,p,s,ga,ap,rect⟩

include Z Z' inj all reg dst gen ev gs in
theoremₛ point_iff {y : N₁.Domain} :
    EventPoint_d N₁ G' (ι w) (ι L) y ↔
      N₁.MemberSubset y (ι w) ∧ RectangleHits M N₁ ι w P D V d A K Ψ y := by
  apply and_congr_right
  intro _
  constructor
  · intro read a p s U u ga ap cl cu ok
    obtain_dep ⟨E,val⟩ := event_exists Z D V A K u reg
    have ue := (ev.2 U E).mpr ⟨cl,u,cu,val⟩
    exact read (ι U) (ι E) ((edge U E L).mp ue) ((gs _).mpr
      ⟨E,⟨val.1,a,ga,val.2.1 a (gen.proper a ga).1 p s ap ok⟩,rfl⟩)
  intro hits U' E' uv ge
  obtain_dep ⟨U,E,ue,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all uv
  obtain_dep ⟨X,gx,eq⟩ := (gs _).mp ge
  have h := inj eq
  subst X
  obtain_dep ⟨cl,u,cu,val⟩ := (ev.2 U E).mp ue
  obtain_dep ⟨a,p,s,ga,ap,ok⟩ := event_hit Z dst gen reg val gx.2
  exact hits a p s U u ga ap cl cu ok

include Z inj all py src hb dst gen reg in
theoremₛ nonexceptional (high : ∀ a, M.mem a T → ent a b R)
    (alg : BooleanZF.Cba_d pairs B O z)
    (table : LabelTable_d pairs w P T R D V d A K C H)
    (occ : Occurrences_d M T R C S H)
    {y : N₁.Domain} (hits : RectangleHits M N₁ ι w P D V d A K Ψ y) :
    y ≠ ι w := by
  intro eq
  subst y
  obtain_dep ⟨a,_,x,gx,ax⟩ := (occurrence_generic Z src hb high dst reg alg occ gen).inhabited
  obtain_dep ⟨_,_,p,s,U,u,xp,cl,cu,rect,tag⟩ := (table a x).mp ax
  have pts := hits x p s U u gx xp cl cu rect
  obtain_dep ⟨_,m,hm,dec⟩ := cl
  obtain_dep ⟨v,hv,ag⟩ := pts (ι m) ((mem).mpr hm)
  obtain_dep ⟨t,ht,rfl⟩ := (all U v).mp hv
  have wu := dec t ht w ((py w).mpr (fun _ h => h)) (flip ((old_agree ι inj all).mp ag))
  obtain_dep ⟨k,hk,_,_,code,_⟩ := tag w wu
  exact (Prefix.unary_read Z code).2 hk

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
