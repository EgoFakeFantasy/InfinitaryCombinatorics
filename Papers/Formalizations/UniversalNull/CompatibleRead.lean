import Formalizations.UniversalNull.LabelRect
import Formalizations.UniversalNull.RandomRectTruth
import Formalizations.UniversalNull.DiagonalOldClopen

/-! Simultaneous label rectangles cannot carry incompatible labels.
A common stronger random section decides one old prefix for both tests. -/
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
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all

include inj all in
theoremₛ common_old_point (cu : Clopen_d M w P U) (cy : Clopen_d M w P Y)
    {x' : N₁.Domain} (xu : InTree_d N₁ (ι w) (ι U) x') (xy : InTree_d N₁ (ι w) (ι Y) x') :
    ∃ x, M.mem x U ∧ M.mem x Y := by
  obtain_dep ⟨_,n,hn,dec⟩ := cu
  obtain_dep ⟨a,ha,xa⟩ := xu (ι n) ((mem).mpr hn)
  obtain_dep ⟨c,hc,xc⟩ := xy (ι n) ((mem).mpr hn)
  obtain_dep ⟨u,hu,rfl⟩ := (all U a).mp ha
  obtain_dep ⟨v,hv,rfl⟩ := (all Y c).mp hc
  exact ⟨v,dec u hu v (cy.1 v hv) ((old_agree ι inj all).mp (link (flip xa) xc)),hv⟩

include hw py sys in
theoremₛ common_label (hp : M.mem p D)
    (u : Tagged_d pairs w P R p U t) (v : Tagged_d pairs w P R p Y a)
    (xu : M.mem x U) (xy : M.mem x Y) : Cmp_d M T R T t a := by
  obtain_dep ⟨k,hk,s,hs,sx,b',sb,bt⟩ := u x xu
  obtain_dep ⟨l,hl,r,hr,rx,c,rc,ca⟩ := v x xy
  obtain ⟨rfl,rfl⟩ := Prefix.unary_decode Z hw py hk hl hs hr sx rx
  have fp := ((sys.2.1 p).mp hp).1
  have eq := unique Z fp sb rc
  have hb' := label_mem Z fp sb
  exact ⟨b',⟨hb',properC hb',bt⟩,eq.symm ▸ ca⟩

variable {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
local_alias "Ext" => extension_l M zf D V D Ω

include Z ord step gen ck in
theoremₛ inside_below (hx : M.mem x C) (yq : KPair_d M y q h)
    (yx : down y x) (gq : Ω q) (xp : KPair_d M x p s)
    (cu : Check_d M d U u) (rect : Rect_d M D V A K u p s)
    {A' J' P' h' : (Ext).Domain}
    (va : Qval_d M D V D Ω A A') (vj : Qval_d M D V D Ω J J')
    (fact : Factor_d (pairing (preserves_zfc_l ord Z gen)) J' A' P')
    (vh : Qval_d M D V D Ω h h') (cond : (Ext).mem h' A')
    (e : M.Domain → (Ext).Domain)
    (chk : ∀ a l, Check_d M d a l → Qval_d M D V D Ω l (e a)) :
    ∀ a, (Ext).mem a h' → InTree_d (Ext) (e w) (e U) a := by
  obtain ⟨qp,rel⟩ := (two_step_le_l step yx.1 hx yq xp).mp yx.2.2
  obtain ⟨sw,hp,_⟩ := (two_step_mem_l step xp).mp hx
  have gp := gen.upward q p gq hp.1 qp.2.2
  have ns : Name_d M D s := ⟨W,sw,step.closed⟩
  obtain_dep ⟨s',vs⟩ := name_value_l (R := V) (z := D) (U := Ω) ns
  have good := (rect_truth Z ord gen va (chk w K ck) (chk U u cu) vs).mp ⟨p,gp,rect⟩
  have le := (rel_force_truth_l ord zf gen vh vs vj).mp ⟨q,gq,rel⟩
  obtain_dep ⟨_,_,random,_⟩ := fact
  exact fun a ha => good.2 a (((random.2.1.2.2.2.1 h' cond s' good.1).mp le) a ha)

include Z ord names step ck in
theoremₛ common_rectangle (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {p' s' Y v : M.Domain} (hx : M.mem x C) (hy : M.mem y C)
    (xp : KPair_d M x p s) (cl : Clopen_d M w P U) (cu : Check_d M d U u)
    (rect : Rect_d M D V A K u p s)
    (yp : KPair_d M y p' s') (cl' : Clopen_d M w P Y) (cv : Check_d M d Y v)
    (rect' : Rect_d M D V A K v p' s')
    (common : cmp x y) :
    ∃ q, M.mem q D ∧ ent q p V ∧ ent q p' V ∧ ∃ j, M.mem j U ∧ M.mem j Y := by
  obtain_dep ⟨r,rx,ry⟩ := common
  obtain_dep ⟨q,h,rq,hW,hq,_⟩ := (step.conditions r).mp rx.1
  have qp := ((two_step_le_l step rx.1 hx rq xp).mp rx.2.2).1
  have qp' := ((two_step_le_l step rx.1 hy rq yp).mp ry).1
  obtain_dep ⟨Ω,gen,gq⟩ := internal_generic_l ord enum onto hq.1 hq.2.1
  have gd := gen.upward q d gq step.base hq.2.2
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l ord zf gen gd
  have ez := preserves_zfc_l ord Z gen
  obtain_dep ⟨A',va⟩ := name_value_l (R := V) (z := D) (U := Ω) names.1
  obtain_dep ⟨J',vj⟩ := name_value_l (R := V) (z := D) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := V) (z := D) (U := Ω) names.2.2.1
  have nh : Name_d M D h := ⟨W,hW,step.closed⟩
  obtain_dep ⟨h',vh⟩ := name_value_l (R := V) (z := D) (U := Ω) nh
  have fact := read_random Z ord names gen hq.1 gq va vj vp
  have cond := (two_step_fiber_l ord zf gen step gd va h').mpr ⟨r,q,h,rx.1,gq,rq,vh⟩
  have a1 := inside_below Z ord step ck gen hx rq rx gq xp cu rect va vj fact vh cond e chk
  have a2 := inside_below Z ord step ck gen hy rq ⟨rx.1,rx.2.1,ry⟩ gq yp cv rect' va vj fact vh cond e chk
  obtain_dep ⟨w',hw',random,_⟩ := fact
  have pos := ((random.1 h').mp cond).2
  have some : ∃ x, (extension_l M zf D V D Ω).mem x h' := by
    apply Classical.byContradiction
    intro no
    have py' := random.2.1.1
    exact pos (CantorMass.singleton ez hw' py' ((py' w').mpr (fun _ h => h))
      (fun x xx => (no ⟨x,xx⟩).elim))
  obtain_dep ⟨a',ha'⟩ := some
  obtain_dep ⟨y',yu,yy⟩ := common_old_point e inj all cl cl' (a1 a' ha') (a2 a' ha')
  exact ⟨q,hq.1,qp.2.2,qp'.2.2,y',yu,yy⟩

include src hw py sys ord names step ck in
theoremₛ compatible_labels (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ht : M.mem t T) (ha : M.mem a T) (hx : M.mem x C) (hy : M.mem y C)
    (tx : LabelRect_d pairs w P R D V d A K t x) (ay : LabelRect_d pairs w P R D V d A K a y)
    (common : cmp x y) : Cmp_d M T R T t a := by
  obtain_dep ⟨p,s,U,u,xp,cl,cu,rect,tag⟩ := tx
  obtain_dep ⟨p',s',Y,v,yp,cl',cv,rect',tag'⟩ := ay
  obtain_dep ⟨q,hq,qp,qp',y',yu,yy⟩ := common_rectangle Z ord names step ck enum onto hx hy
    xp cl cu rect yp cl' cv rect' common
  exact common_label Z hw py sys hq (tagged_refine Z sys ht qp tag src)
    (tagged_refine Z sys ha qp' tag' src) yu yy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
