import Formalizations.UniversalNull.Keyed

/-! The internal set of lifted actions. Regular opens transform by
inverse image, so translating twice reverses composition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
variable {A C E H J K Y U G S z F L W : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate KeyGroup_d / keyGroup_m (w P z C H A R G) in M using I :=
  ⟪∀ h, h ∈ G ↔ ∃ l, keyed_sat_l(w,P,z,C,H,l) ∧ lift_sat_l(C,A,R,l,h)⟫

theoremₛ key_group (w P z C H A R : M.Domain) :
    ∃ G, KeyGroup_d pairs w P z C H A R G := by
  obtainₛ B,prod := ⟪A × A⟫ using pairs
  obtainₛ G,cut := ⟪h ∈ 𝒫(B) | ∃ l, keyed_sat_l(w,P,z,C,H,l) ∧ lift_sat_l(C,A,R,l,h)⟫ using pairs
  refine ⟨G,fun h => (cut h).trans ⟨And.right,?_⟩⟩
  rintro ⟨l,key,lift⟩
  exact ⟨graph_sub Z prod lift.1.1.1,l,key,lift⟩

theoremₛ read_motion (aut : Aut_d M C H C l) (lift : Lift_d pairs C A R l h)
    (xy : ent x y h) (cd : ent c d l) : M.mem c y ↔ M.mem d x := by
  have hc := (aut.domain c d cd).1
  refine (((lift.2.1 x y).mp xy).2 c).trans ⟨?_,fun dx => ⟨hc,proper Z hc,d,cd,dx⟩⟩
  rintro ⟨_,_,e,ce,ex⟩
  exact (aut.functional c e d ce cd) ▸ ex

theoremₛ write_motion (aut : Aut_d M C H C l) (lift : Lift_d pairs C A R l h)
    (big : Regular_d M C H A R z) (hx : M.mem x A) (hy : M.mem y A)
    (law : ∀ c d, ent c d l → (M.mem c y ↔ M.mem d x)) : ent x y h := by
  refine (lift.2.1 x y).mpr ⟨hx,?_⟩
  intro c
  constructor
  · intro cy
    obtain ⟨hc,nc⟩ := ((big.1 y).mp hy).1 c cy
    obtain_dep ⟨d,cd⟩ := aut.total c hc
    exact ⟨hc,nc,d,cd,(law c d cd).mp cy⟩
  rintro ⟨_,_,d,cd,dx⟩
  exact (law c d cd).mpr dx

theoremₛ key_action (hw : M.IsOmega w) (plain : Ordinary_d pairs D V E J C H)
    (O : Cond_order_d M C H C) (big : Regular_d M C H A R z)
    (group : KeyGroup_d pairs w P z C H A R G) :
    ∃ K, Action_d pairs A R G K := by
  obtainₛ K,cut := ⟪x ∈ A | ∀ h ∈ G, entry_sat_l(x,x,h)⟫
  have act h (hh : M.mem h G) := (group h).mp hh
  refine ⟨K,?_,?_,?_,?_,cut⟩
  · intro h hh
    obtain_dep ⟨_,_,lift⟩ := act h hh
    exact ⟨lift.1,lift.2.2⟩
  · intro x hx
    obtain_dep ⟨l,key,id⟩ := keyed_id Z hw plain P z
    obtain_dep ⟨h,lift⟩ := lift_motion Z O big key.1
    refine ⟨h,(group h).mpr ⟨l,key,lift⟩,write_motion Z key.1 lift big hx hx ?_⟩
    intro c d cd
    rw [((id c d).mp cd).2]
  · rintro x y ⟨h,hh,xy⟩
    obtain_dep ⟨l,key,lift⟩ := act h hh
    obtain_dep ⟨m,key',inv⟩ := keyed_inverse Z key
    obtain_dep ⟨g,lift'⟩ := lift_motion Z O big key'.1
    exact ⟨g,(group g).mpr ⟨m,key',lift'⟩,write_motion Z key'.1 lift' big
      (lift.1.1.1.output_mem_of_pairMember xy) (lift.1.1.1.input_mem_of_pairMember xy)
      fun c d cd => (read_motion Z key.1 lift xy ((inv c d).mp cd)).symm⟩
  rintro x y u ⟨h,hh,xy⟩ ⟨g,hg,yu⟩
  obtain_dep ⟨l,key,lift⟩ := act h hh
  obtain_dep ⟨m,key',lift'⟩ := act g hg
  obtain_dep ⟨n,key'',comp⟩ := keyed_comp Z hw key' key
  obtain_dep ⟨j,lift''⟩ := lift_motion Z O big key''.1
  refine ⟨j,(group j).mpr ⟨n,key'',lift''⟩,write_motion Z key''.1 lift'' big
    (lift.1.1.1.input_mem_of_pairMember xy) (lift'.1.1.1.output_mem_of_pairMember yu) ?_⟩
  intro c d cd
  obtain_dep ⟨a,ca,ad⟩ := (comp c d).mp cd
  exact (read_motion Z key'.1 lift' yu ca).trans (read_motion Z key.1 lift xy ad)

theoremₛ label_fixed (coords : Coords_d M C f g) (big : Regular_d M C H A R z)
    (group : KeyGroup_d pairs w P z C H A R G) (act : Action_d pairs A R G K)
    (iu : Image_d M A g U) : M.MemberSubset U K := by
  intro x hx
  obtain ⟨xa,sat⟩ := (iu x).mp hx
  refine (act.2.2.2.2 x).mpr ⟨xa,?_⟩
  intro h hh
  obtain_dep ⟨l,key,lift⟩ := (group h).mp hh
  apply write_motion Z key.1 lift big xa xa
  intro c d cd
  obtain_dep ⟨_,_,_,move⟩ := key.2
  obtain_dep ⟨p,q,a,cp,dq,_⟩ := move c d cd
  obtain ⟨hc,hd⟩ := key.1.domain c d cd
  have ca := (coords.2 c a).mpr ⟨hc,p,cp⟩
  have da := (coords.2 d a).mpr ⟨hd,q,dq⟩
  exact ⟨sat c d a ca da,sat d c a da ca⟩

theoremₛ forest_stable (sys : System_d pairs w P X T S b D V)
    (plain : Ordinary_d pairs D V E J C H) (coords : Coords_d M C f g)
    (group : KeyGroup_d pairs w P z C H A R G) (iy : Image_d M A f Y) :
    ∀ y, M.mem y Y → ∀ x, Moves_d pairs G y x → M.mem x Y := by
  rintro y hy x ⟨h,hh,yx⟩
  obtain_dep ⟨l,key,lift⟩ := (group h).mp hh
  obtain_dep ⟨σ,perm,_,move⟩ := key.2
  refine (iy x).mpr ⟨lift.1.1.1.output_mem_of_pairMember yx,?_⟩
  intro c d p cp dp cx
  obtain_dep ⟨hc,_,pair⟩ := (coords.1 c p).mp cp
  obtain_dep ⟨hd,_,pair'⟩ := (coords.1 d p).mp dp
  obtain_dep ⟨u,cu⟩ := key.1.total c hc
  obtain_dep ⟨v,dv⟩ := key.1.total d hd
  obtain_dep ⟨s,q,a,cs,uq,mq⟩ := move c u cu
  obtain_dep ⟨t,r,e,dt,vr,mr⟩ := move d v dv
  have sp := (kpair_injective_l M cs pair).1
  have tp := (kpair_injective_l M dt pair').1
  subst s t
  have hu := (key.1.domain c u cu).2
  have hv := (key.1.domain d v dv).2
  have mem i j k (hi : M.mem i C) (ij : KPair_d M i j k) : M.mem j D := by
    obtain_dep ⟨s,hs,_,_,pair⟩ := (plain.1 i).mp hi
    exact (kpair_injective_l M pair ij).1 ▸ hs
  have eq : q = r := by
    apply label_ext Z sys.1 ((sys.2.1 q).mp (mem u q a hu uq)).1 ((sys.2.1 r).mp (mem v r e hv vr)).1
    intro i hi j hj t
    obtain_dep ⟨k,ik⟩ := perm.total i hi
    exact (mq i hi k ik j hj t).trans (mr i hi k ik j hj t).symm
  subst r
  exact (read_motion Z key.1 lift yx dv).mpr (((iy y).mp hy).2 u v q
    ((coords.1 u q).mpr ⟨hu,a,uq⟩) ((coords.1 v q).mpr ⟨hv,e,vr⟩)
    ((read_motion Z key.1 lift yx cu).mp cx))

theoremₛ forest_trivial (plain : Ordinary_d pairs D V E J C H)
    (oE : Cond_order_d M E J E) (O : Cond_order_d M C H C)
    (coords : Coords_d M C f g) (big : Regular_d M C H A R z)
    (group : KeyGroup_d pairs w P z C H A R G) (iy : Image_d M A f Y)
    (act : Action_d pairs A R G K)
    (hom : ∀ p, M.mem p D → ∀ q, M.mem q D → ∃ σ θ s r, Swap_d pairs w σ ∧
      Transport_d pairs w P D V σ θ ∧ ent p s θ ∧ M.mem r D ∧ ent r s V ∧ ent r q V) :
    ∀ y, M.mem y Y → M.mem y K → y ≠ z → ∀ x, M.mem x A → ent x y R := by
  intro y hy fixed ne x hx
  obtain ⟨ya,sat⟩ := (iy y).mp hy
  have openY := (big.1 y).mp ya
  obtain_dep ⟨d,dy⟩ := nonempty_open Z big ne
  have hd := (openY.1 d dy).1
  obtain_dep ⟨q,hq,a,_,dq⟩ := (plain.1 d).mp hd
  refine (big.2.2 x y).mpr ⟨hx,ya,?_⟩
  intro c cx
  obtain ⟨hc,nc⟩ := ((big.1 x).mp hx).1 c cx
  apply openY.2.2 c hc nc
  intro t tc
  obtain_dep ⟨p,hp,b,hb,tp⟩ := (plain.1 t).mp tc.1
  obtain_dep ⟨σ,θ,s,r,sw,trans,ps,hr,rs,rq⟩ := hom p hp q hq
  obtain_dep ⟨l,key,map⟩ := product_move Z plain big.2.1 sw trans
  obtain_dep ⟨h,lift⟩ := lift_motion Z O big key.1
  have yy := ((act.2.2.2.2 y).mp fixed).2 h ((group h).mpr ⟨l,key,lift⟩)
  obtain_dep ⟨u,uq⟩ := (pairs).total q b
  obtain_dep ⟨v,vr⟩ := (pairs).total r b
  obtain_dep ⟨j,js⟩ := (pairs).total s b
  have hu := (plain.1 u).mpr ⟨q,hq,b,hb,uq⟩
  have hv := (plain.1 v).mpr ⟨r,hr,b,hb,vr⟩
  have uy := sat d u q ((coords.1 d q).mpr ⟨hd,a,dq⟩) ((coords.1 u q).mpr ⟨hu,b,uq⟩) dy
  have vu := (plain.2 v u).mpr ⟨hv,hu,(coord vr uq).mpr ⟨rq,oE.refl b hb⟩⟩
  have vy := openY.2.1 u v hu ⟨hv,proper Z hv,vu⟩ uy
  have tj := map t j p s b tc.1 tp js ps
  have vj := (plain.2 v j).mpr
    ⟨hv,(key.1.domain t j tj).2,(coord vr js).mpr ⟨rs,oE.refl b hb⟩⟩
  obtain_dep ⟨e,ev⟩ := key.1.onto v hv
  have he := (key.1.domain e v ev).1
  exact ⟨e,⟨he,proper Z he,(key.1.order e t v j ev tj).mpr vj⟩,
    (read_motion Z key.1 lift yy ev).mpr vy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
