import Formalizations.UniversalNull.CorrectSquare

/-! Work in the model containing the filter on the common factor.
Forgetting that coordinate is dense and reflects compatibility on
the two quotient orders. The old order is recompleted in this model. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {A B E F G H I J K L S U W Y z : M.Domain}

variable {C O N Q u v o : M.Domain}
section
variable (M : Structure.{u})
set_predicate FactorFilter_d / factorFilter_m (E J G) in M :=
  ⟪G ⊆ E ∧ (∃ e, e ∈ G) ∧
    (∀ e ∈ G, ∀ b ∈ E, entry_sat_l(e,b,J) → b ∈ G) ∧
    ∀ e ∈ G, ∀ b ∈ G, ∃ a ∈ G, entry_sat_l(a,e,J) ∧ entry_sat_l(a,b,J)⟫

set_predicate FibreOrders_d / fibreOrders_m (D E C p q T G X Y F) in M :=
  ⟪(∀ c, c ∈ X ↔ c ∈ C ∧ ∃ d, ∃ e ∈ G, kpair_sat_l(c,d,e)) ∧
    (∀ d, d ∈ Y ↔ d ∈ D ∧ ∃ i, entry_sat_l(d,i,p) ∧ ∃ e ∈ G,
      ∃ j, entry_sat_l(e,j,q) ∧ entry_sat_l(j,i,T)) ∧
    ∀ c d, entry_sat_l(c,d,F) ↔ c ∈ X ∧ ∃ e ∈ G, kpair_sat_l(c,d,e)⟫
end

include Z in
theoremₛ fibre_orders (grid : Grid_d M D V E J p q C H) (G T : M.Domain) :
    ∃ X Y F, FibreOrders_d M D E C p q T G X Y F := by
  obtainₛ X,firstCut := ⟪c ∈ C | ∃ d, ∃ e ∈ G, kpair_sat_l(c,d,e)⟫
  obtainₛ Y,secondCut := ⟪d ∈ D | ∃ i, entry_sat_l(d,i,p) ∧ ∃ e ∈ G,
      ∃ j, entry_sat_l(e,j,q) ∧ entry_sat_l(j,i,T)⟫
  obtainₛ F,fn,graph := ⟪c ∈ X ↦ d ∈ D | ∃ e ∈ G, kpair_sat_l(c,d,e)⟫ using pairs
  case unique =>
    rintro c _ d a ⟨_,_,h⟩ ⟨_,_,k⟩
    exact (kpair_injective_l M h k).1
  case bound =>
    rintro c d hc ⟨_,_,h⟩
    obtain_dep ⟨a,ha,_,_,k,_⟩ := (grid.1 c).mp ((firstCut c).mp hc).1
    exact (kpair_injective_l M k h).1 ▸ ha
  exact ⟨X,Y,F,firstCut,secondCut,graph⟩

theoremₛ dense_fibre (od : Cond_order_d M D V D) (oe : Cond_order_d M E J E)
    (oi : Cond_order_d M I T I)
    (left : Projection_d pairs D V I T p) (right : Projection_d pairs E J I T q)
    (grid : Grid_d M D V E J p q C H) (filter : FactorFilter_d M E J G)
    (parts : FibreOrders_d M D E C p q T G X Y F) : Dmap_d X H C Y V D F := by
  obtain ⟨xc,yd,graph⟩ := parts
  have unpack {c d} (cd : ent c d F) :
      M.mem c X ∧ M.mem c C ∧ M.mem d D ∧ ∃ e, M.mem e G ∧ KPair_d M c d e ∧
        ∃ i, ent d i p ∧ ent e i q := by
    obtain_dep ⟨cx,e,eg,key⟩ := (graph c d).mp cd
    have cc := ((xc c).mp cx).1
    obtain_dep ⟨a,ha,b,_,pair,match'⟩ := (grid.1 c).mp cc
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair key
    exact ⟨cx,cc,ha,_,eg,key,match'⟩
  have pack {d i e j} (di : ent d i p) (eg : M.mem e G) (ej : ent e j q) (ji : ent j i T) :
      ∃ c a, ent c a F ∧ ent a d V ∧ KPair_d M c a e := by
    obtain_dep ⟨a,ha,ad,aj⟩ := left.2.2.2 d i di j (right.1.output_mem_of_pairMember ej) ji
    obtain_dep ⟨c,key⟩ := (pairs).total a e
    have cc := (grid.1 c).mpr ⟨a,ha,e,filter.1 e eg,key,j,aj,ej⟩
    exact ⟨c,a,(graph c a).mpr ⟨(xc c).mpr ⟨cc,a,e,eg,key⟩,e,eg,key⟩,ad,key⟩
  constructor
  · intro c cx _
    obtain_dep ⟨_,d,hit⟩ := (xc c).mp cx
    exact ⟨d,(graph c d).mpr ⟨cx,hit⟩⟩
  · intro c d cd
    obtain_dep ⟨cx,cc,hd,e,eg,_,i,di,ei⟩ := unpack cd
    exact ⟨⟨cx,proper Z cc⟩,(yd d).mpr ⟨hd,i,di,e,eg,i,ei,
      oi.refl i (left.1.output_mem_of_pairMember di)⟩,proper Z hd⟩
  · intro c d a cd ca
    obtain_dep ⟨_,_,_,k⟩ := (graph c d).mp cd
    obtain_dep ⟨_,_,_,h⟩ := (graph c a).mp ca
    exact (kpair_injective_l M k h).1
  · intro c b d a cd ba cb
    obtain_dep ⟨_,_,_,k⟩ := (graph c d).mp cd
    obtain_dep ⟨_,_,_,h⟩ := (graph b a).mp ba
    exact ((coord k h).mp ((grid.2 c b).mp cb).2.2).1
  · rintro c b d a cd ba ⟨t,td,ta⟩
    obtain_dep ⟨_,cc,hd,e,eg,key,_⟩ := unpack cd
    obtain_dep ⟨_,bc,ha,u,ug,pair,_⟩ := unpack ba
    obtain_dep ⟨_,i,ti,v,vg,j,vj,ji⟩ := (yd t).mp td.1
    obtain_dep ⟨l,lg,le,lu⟩ := filter.2.2.2 e eg u ug
    obtain_dep ⟨s,sg,sl,sv⟩ := filter.2.2.2 l lg v vg
    obtain_dep ⟨k,hk,sk⟩ := right.1.2.2 s (filter.1 s sg)
    obtain_dep ⟨r,x,rx,xt,tag⟩ := pack ti sg sk
      (oi.trans k j i hk (right.1.output_mem_of_pairMember vj) (left.1.output_mem_of_pairMember ti)
        (right.2.2.1 s v k j sk vj sv) ji)
    obtain_dep ⟨xr,rc,hx,_⟩ := unpack rx
    have ht := left.1.input_mem_of_pairMember ti
    refine ⟨r,⟨xr,proper Z rc,(grid.2 r c).mpr ⟨rc,cc,(coord tag key).mpr
      ⟨od.trans x t d hx ht hd xt td.2.2,?_⟩⟩⟩,(grid.2 r b).mpr
        ⟨rc,bc,(coord tag pair).mpr ⟨od.trans x t a hx ht ha xt ta,?_⟩⟩⟩
    · exact oe.trans s l e (filter.1 s sg) (filter.1 l lg) (filter.1 e eg) sl le
    exact oe.trans s l u (filter.1 s sg) (filter.1 l lg) (filter.1 u ug) sl lu
  intro d dy _
  obtain_dep ⟨_,i,di,e,eg,j,ej,ji⟩ := (yd d).mp dy
  obtain_dep ⟨c,a,ca,ad,_⟩ := pack di eg ej ji
  exact ⟨c,a,ca,ad⟩

theorem restrict_order (oD : Cond_order_d M D V D) (sub : M.MemberSubset X D) :
    Cond_order_d M X V D :=
  ⟨fun x h => oD.refl x (sub x h),
    fun x y z a b c => oD.trans x y z (sub x a) (sub y b) (sub z c),
    fun x h => oD.zero x (sub x h)⟩

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Recompleted_d / recompleted_m (X H C A R z) in M using I₀ :=
  ⟪(∀ U, U ∈ A ↔ ropen_sat_l(X,H,C,U)) ∧
    (∀ U W, entry_sat_l(U,W,R) ↔ U ∈ A ∧ W ∈ A ∧ U ⊆ W) ∧
    BooleanZF.cba_sat_l(A,R,z)⟫

set_predicate FibreCompletion_d / fibreCompletion_m () bound in M using I₀ :=
  ⟪∀ D V E J I T p q C H G,
    cond_order_sat_l(D,V,D) → cond_order_sat_l(E,J,E) → cond_order_sat_l(I,T,I) →
    projection_sat_l(D,V,I,T,p) → projection_sat_l(E,J,I,T,q) →
    grid_sat_l(D,V,E,J,p,q,C,H) → factorFilter_sat_l(E,J,G) →
    ∃ X Y F, fibreOrders_sat_l(D,E,C,p,q,T,G,X,Y,F) ∧
      cond_order_sat_l(X,H,C) ∧ cond_order_sat_l(Y,V,D) ∧ (∃ c, c ∈ X) ∧
      (∀ d ∈ Y, ∃ c a, entry_sat_l(c,a,F) ∧ entry_sat_l(a,d,V)) ∧
      (∀ c b d a, entry_sat_l(c,d,F) → entry_sat_l(b,a,F) →
        cmp_sat_l(Y,V,D,d,a) → cmp_sat_l(X,H,C,c,b)) ∧
      ∃ A R z B S t L, Recompleted_d(X,H,C,A,R,z) ∧ Recompleted_d(Y,V,D,B,S,t) ∧
        Formula.satisfies_isBijectionFromTo_iff(L,B,A) ∧ BooleanZF.cbh_sat_l(B,S,t,A,R,z,L) ∧
        ∀ U W, entry_sat_l(U,W,L) ↔ U ∈ B ∧ rpull_sat_l(X,C,F,U,W)⟫
end

theoremₛ fibre_completion_in_model : FibreCompletion_d pairs := by
  intro D V E J I T p q C H G od oe oi left right grid filter
  obtain_dep ⟨X,Y,F,parts⟩ := fibre_orders Z grid G T
  have map := dense_fibre Z od oe oi left right grid filter parts
  have ox := restrict_order (order Z grid od oe) (fun x h => ((parts.1 x).mp h).1)
  have oy := restrict_order od (fun d h => ((parts.2.1 d).mp h).1)
  obtain_dep ⟨e,eg⟩ := filter.2.1
  obtain_dep ⟨i,hi,ei⟩ := right.1.2.2 e (filter.1 e eg)
  obtain_dep ⟨d,hd,di⟩ := left.2.1 i hi
  obtain_dep ⟨c,key⟩ := (pairs).total d e
  have cc := (grid.1 c).mpr ⟨d,hd,e,filter.1 e eg,key,i,di,ei⟩
  have cx := (parts.1 c).mpr ⟨cc,d,e,eg,key⟩
  obtain_dep ⟨A,R,z,B,S,t,L,oa,ra,ca,ob,rb,cb,bij,hom,graph⟩ :=
    Dmap_d.completion_l zf map ox oy
  exact ⟨X,Y,F,parts,ox,oy,⟨c,cx⟩,fun a ay =>
    map.dense a ay (proper Z ((parts.2.1 a).mp ay).1),map.compat,
    A,R,z,B,S,t,L,⟨oa,ra,ca⟩,⟨ob,rb,cb⟩,bij,hom,graph⟩

def fibreCompletion : Sentence := ⟨fibreCompletion_m,fibreCompletion_m_freeClosed⟩

theoremₛ derives_fibreCompletion : Derives ZFC fibreCompletion := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (fibreCompletion_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (fibre_completion_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
