import Formalizations.UniversalNull.FrontRectangle
import Formalizations.UniversalNull.EventClosure

/-! Lifting the simultaneous front and the positive restricted section
back to a single condition of the actual two-step forcing. -/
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

include Z ord names step dst ck in
theoremₛ dense_rectangle (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (tagged : M.Domain → M.Domain → M.Domain → Prop)
    (piece : ∀ {N : Structure.{u}} (Z' : N.Models ZFC) (ι : M.Domain → N.Domain),
      Function.Injective ι → (∀ q v, N.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v) →
      ∀ {Ω}, Generic_d M D V D Ω → ∀ {P' A' J' s' : N.Domain},
        Factor_d (pairing Z') J' A' P' → N.mem s' A' →
        ∃ p U t, Ω p ∧ M.mem t T ∧ M.mem t E ∧ Clopen_d M w P U ∧ tagged p U t ∧
          ∃ v, Entry_d N v s' J' ∧ InsideTree_d N A' (ι w) (ι U) v)
    (stable : ∀ {p q U t}, M.mem t T → ent q p V → tagged p U t → tagged q U t)
    (hx : M.mem x C) :
    ∃ y, down y x ∧ ∃ t, M.mem t T ∧ M.mem t E ∧ ∃ l a U u, KPair_d M y l a ∧
      Clopen_d M w P U ∧ Check_d M d U u ∧ Rect_d M D V A K u l a ∧ tagged l U t := by
  obtain_dep ⟨q,h,xq,hW,hq,_⟩ := (step.conditions x).mp hx
  obtain_dep ⟨Ω,gen,gq⟩ := internal_generic_l ord enum onto hq.1 hq.2.1
  have gd := gen.upward q d gq step.base hq.2.2
  obtain_dep ⟨ι,chk,all,inj⟩ := check_map_l ord zf gen gd
  have ez := preserves_zfc_l ord Z gen
  obtain_dep ⟨A',va⟩ := name_value_l (R := V) (z := D) (U := Ω) names.1
  obtain_dep ⟨J',vj⟩ := name_value_l (R := V) (z := D) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := V) (z := D) (U := Ω) names.2.2.1
  have nh : Name_d M D h := ⟨W,hW,step.closed⟩
  obtain_dep ⟨h',vh⟩ := name_value_l (R := V) (z := D) (U := Ω) nh
  have fact := read_random Z ord names gen hq.1 gq va vj vp
  have cond := (two_step_fiber_l ord zf gen step gd va h').mpr ⟨x,q,h,hx,gq,xq,vh⟩
  obtain_dep ⟨p,U,t,gp,ht,te,cl,tag,v,vh',inside⟩ :=
    piece ez ι inj all gen fact cond
  obtain_dep ⟨r,gr,rq,rp⟩ := gen.directed q p gq gp
  obtain ⟨hr,nr⟩ := gen.proper r gr
  obtain_dep ⟨z,zr,zx⟩ := two_step_lift_l ord zf step dst names.2.1 hx xq (r := r) ⟨hr,nr,rq⟩
  obtain_dep ⟨u,cu,_⟩ := zf_check_l M zf step.base U
  obtain_dep ⟨y,l,a,yz,yl,rect⟩ := realize_rect Z ord gen step dst zx.1 zr gr va vj
    (chk w K ck) (chk U u cu) vh vh' inside
  have lr := ((two_step_le_l step yz.1 zx.1 yl zr).mp yz.2.2).1
  have lp := ord.trans l r p lr.1 hr (gen.proper p gp).1 lr.2.2 rp
  exact ⟨y,below_trans_l dst hx yz zx,t,ht,te,l,a,U,u,yl,cl,cu,rect,stable ht lp tag⟩

include hw py src hb sys ord names step dst ck in
theoremₛ dense_read (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (dense : DenseLabels_d M T R E) (hx : M.mem x C) :
    ∃ y, down y x ∧ ∃ t, M.mem t T ∧ M.mem t E ∧ LabelRect_d pairs w P R D V d A K t y := by
  exact dense_rectangle Z ord names step dst ck enum onto (Tagged_d pairs w P R)
    (fun {_} Z' ι inj all {_} gen {_ _ _ _} fact hr => front_piece Z hw py src hb sys Z' ι inj all gen dense fact hr)
    (fun {_ _ _ _} ht lp tag => tagged_refine Z sys ht lp tag src) hx

include src sys step in
theoremₛ raised_read (ht : M.mem t T) (ha : M.mem a T) (ta : ent t a R)
    (hx : M.mem x C) (occ : LabelRect_d pairs w P R D V d A K t x) :
    LabelRect_d pairs w P R D V d A K a x := by
  obtain_dep ⟨p,s,U,u,xp,cl,cu,rect,tag⟩ := occ
  have hp := ((two_step_mem_l step xp).mp hx).2.1.1
  refine ⟨p,s,U,u,xp,cl,cu,rect,?_⟩
  intro y hy
  obtain_dep ⟨k,hk,x,hx,xy,c,pc,ct⟩ := tag y hy
  have hc := label_mem Z ((sys.2.1 p).mp hp).1 pc
  exact ⟨k,hk,x,hx,xy,c,pc,src.trans c t a hc ht ha ct ta⟩

include hw py src hb sys ord top names pool step dst ck in
theoremₛ label_occurrences (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (table : LabelTable_d pairs w P T R D V d A K C H) : Occurrences_d M T R C S H := by
  obtain_dep ⟨k,_,hk⟩ := hw.1.1
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    obtain_dep ⟨y,hy,ty⟩ := occur_at_key Z hw py src hb sys ord top names pool step ck enum onto hk ht
    exact ⟨y,hy,(table t y).mpr ⟨ht,hy,ty⟩⟩
  · intro t ht a ha ta x hx tx
    exact (table a x).mpr ⟨ha,hx,raised_read Z src sys step ht ha ta hx ((table t x).mp tx).2.2⟩
  · intro t ht a ha x hx y hy tx ay
    exact compatible_labels Z hw py src sys ord names step ck enum onto ht ha hx hy
      ((table t x).mp tx).2.2 ((table a y).mp ay).2.2
  intro E dense x hx
  obtain_dep ⟨y,yx,t,ht,te,ty⟩ := dense_read Z hw py src hb sys ord names step dst ck enum onto dense hx
  exact ⟨y,yx.1,yx.2.2,t,ht,te,(table t y).mpr ⟨ht,yx.1,ty⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
