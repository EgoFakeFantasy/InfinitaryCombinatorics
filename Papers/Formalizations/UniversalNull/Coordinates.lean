import Formalizations.UniversalNull.CompleteImage
import Formalizations.UniversalNull.Generic
import YesMetaZFC.Model.Forcing.Boolean.PrincipalGraph

/-! Relative product projections. On the Boolean side we identify the
intersection of the coordinate images, including for nonseparative
presentations. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {C H J Q K S A B L E F U Y W z : M.Domain}

variable {I₀ G N M₀ : M.Domain}

section
variable (M : Structure.{u})
set_predicate Image_d / image_m (A f Y) in M :=
  ⟪∀ W, W ∈ Y ↔ W ∈ A ∧ saturated_sat_l(f,W)⟫

set_predicate Composite_d / composite_m (f p r) in M :=
  ⟪∀ c i, entry_sat_l(c,i,r) ↔ ∃ a, entry_sat_l(c,a,f) ∧ entry_sat_l(a,i,p)⟫

set_predicate Coords_d / coords_m (C f g) in M :=
  ⟪(∀ c a, entry_sat_l(c,a,f) ↔ c ∈ C ∧ ∃ b, kpair_sat_l(c,a,b)) ∧
    (∀ c b, entry_sat_l(c,b,g) ↔ c ∈ C ∧ ∃ a, kpair_sat_l(c,a,b))⟫
end

theoremₛ pair_of_coords (coords : Coords_d M C f g) (ca : ent c a f) (cb : ent c b g) :
    KPair_d M c a b := by
  obtain_dep ⟨_,v,cv⟩ := (coords.1 c a).mp ca
  obtain_dep ⟨_,u,cu⟩ := (coords.2 c b).mp cb
  exact (kpair_injective_l M cv cu).2 ▸ cv

theoremₛ common_coordinates (left : Projection_d pairs D V I₀ T p)
    (right : Projection_d pairs E J I₀ T q)
    (grid : Grid_d M D V E J p q C H) :
    ∃ f g r, Projection_d pairs C H D V f ∧ Projection_d pairs C H E J g ∧
      Projection_d pairs C H I₀ T r ∧ Coords_d M C f g ∧
      Composite_d M f p r ∧ Composite_d M g q r := by
  obtain_dep ⟨f,pf,fst⟩ := first Z left right grid
  obtain_dep ⟨g,pg,snd⟩ := second Z left right grid
  obtain_dep ⟨r,pr,comp⟩ := compose Z pf left
  refine ⟨f,g,r,pf,pg,pr,⟨fst,snd⟩,comp,?_⟩
  intro c i
  rw [comp]
  constructor
  · rintro ⟨a,ca,ai⟩
    obtain_dep ⟨hc,b,pair⟩ := (fst c a).mp ca
    obtain_dep ⟨x,_,y,_,pair',j,xj,yj⟩ := (grid.1 c).mp hc
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact ⟨b,(snd c b).mpr ⟨hc,a,pair⟩,(left.1.1.2 a j i xj ai) ▸ yj⟩
  rintro ⟨b,cb,bi⟩
  obtain_dep ⟨hc,a,pair⟩ := (snd c b).mp cb
  obtain_dep ⟨x,_,y,_,pair',j,xj,yj⟩ := (grid.1 c).mp hc
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
  exact ⟨a,(fst c a).mpr ⟨hc,b,pair⟩,(right.1.1.2 b j i yj bi) ▸ xj⟩

theoremₛ fibre_intersection (left : Projection_d pairs D V I₀ T p)
    (right : Projection_d pairs E J I₀ T q)
    (grid : Grid_d M D V E J p q C H) (coords : Coords_d M C f g)
    (comp : Composite_d M f p r) (comp' : Composite_d M g q r) :
    Saturated_d M r W ↔ Saturated_d M f W ∧ Saturated_d M g W := by
  constructor
  · intro sat
    constructor
    · intro c d a ca da
      obtain_dep ⟨hc,b,pair⟩ := (coords.1 c a).mp ca
      obtain_dep ⟨x,_,_,_,pair',i,xi,_⟩ := (grid.1 c).mp hc
      have ai := (kpair_injective_l M pair' pair).1 ▸ xi
      exact sat c d i ((comp c i).mpr ⟨a,ca,ai⟩) ((comp d i).mpr ⟨a,da,ai⟩)
    intro c d b cb db
    obtain_dep ⟨hc,a,pair⟩ := (coords.2 c b).mp cb
    obtain_dep ⟨_,_,y,_,pair',i,_,yi⟩ := (grid.1 c).mp hc
    have bi := (kpair_injective_l M pair' pair).2 ▸ yi
    exact sat c d i ((comp' c i).mpr ⟨b,cb,bi⟩) ((comp' d i).mpr ⟨b,db,bi⟩)
  rintro ⟨sf,sg⟩ c d i ci di cw
  obtain_dep ⟨a,ca,ai⟩ := (comp c i).mp ci
  obtain_dep ⟨b,db,bi⟩ := (comp' d i).mp di
  obtain_dep ⟨x,pair⟩ := (pairs).total a b
  have hx := (grid.1 x).mpr ⟨a,left.1.input_mem_of_pairMember ai,b,right.1.input_mem_of_pairMember bi,
    pair,i,ai,bi⟩
  exact sg x d b ((coords.2 x b).mpr ⟨hx,a,pair⟩) db
    (sf c x a ca ((coords.1 x a).mpr ⟨hx,b,pair⟩) cw)

/- A completed coordinate, with its actual Boolean graph and its image. -/
section
variable (I : kpair_convention_l.Interpretation M)
set_predicate Completed_d / completed_m (C D V f z A R Y) in M using I :=
  ⟪∃ K S F, regular_sat_l(D,V,K,S,z) ∧ BooleanZF.cba_sat_l(K,S,z) ∧
    embedding_sat_l(C,f,K,S,z,A,R,F,Y)⟫
end

theoremₛ complete_coordinate (O : Cond_order_d M C H C) (L₀ : Cond_order_d M D V D)
    (pr : Projection_d pairs C H D V f) (big : Regular_d M C H A R z)
    (tgt : BooleanZF.Cba_d pairs A R z) :
    ∃ Y, Completed_d pairs C D V f z A R Y ∧ Image_d M A f Y ∧ Old_d pairs A R z Y := by
  obtain_dep ⟨K,S,e,fam,empty,ord,alg⟩ := ropen_completion_l zf L₀
  have eq := Z.1.eq_of_same_members e z (fun x => ⟨fun h => (empty x h).elim,
    fun h => (big.2.1 x h).elim⟩)
  subst e
  have small : Regular_d M D V K S z := ⟨fam,empty,ord⟩
  obtain_dep ⟨F,Y,emb⟩ := cylinder_in_model Z C H D V f K S z A R O L₀ pr small big alg tgt
  exact ⟨Y,⟨K,S,F,small,alg,emb⟩,emb.2.2.2.2.1,emb.2.2.2.2.2⟩

include Z in
theoremₛ nonempty_open (big : Regular_d M C H A R z) (ne : X ≠ z) : ∃ c, M.mem c X := by
  apply Classical.byContradiction
  intro no
  exact ne (Z.1.eq_of_same_members X z fun c =>
    ⟨fun h => (no ⟨c,h⟩).elim,fun h => (big.2.1 c h).elim⟩)

theoremₛ cylinder_cone (L₀ : Cond_order_d M D V D)
    (pr : Projection_d pairs C H D V f) (big : Regular_d M C H A R z)
    (image : Image_d M A f Y) (ca : ent c a f) :
    ∃ X, M.mem X Y ∧ M.mem c X ∧ ∀ d, M.mem d X →
      ∃ t v, Below_d M C H C t d ∧ ent t v f ∧ ent v a V := by
  have ha := pr.1.output_mem_of_pairMember ca
  obtain_dep ⟨U,openU,au,minU⟩ := ropen_condition_l zf L₀ ha (proper Z ha)
  obtain_dep ⟨X,pull⟩ := rpull_exists_l zf C C f U
  have xa := (big.1 X).mpr (pull_regular Z pr pull openU)
  have principal : Rpr_d D V D a U := ⟨openU,au,minU⟩
  refine ⟨X,(image X).mpr ⟨xa,fun _ _ _ dp ep dx =>
    (read_pull Z pr pull ep).mpr ((read_pull Z pr pull dp).mp dx)⟩,
    (read_pull Z pr pull ca).mpr au,?_⟩
  intro d dx
  obtain_dep ⟨_,_,p,dp,pu⟩ := (pull d).mp dx
  obtain ⟨hp,np⟩ := openU.1 p pu
  obtain_dep ⟨v,vp,va⟩ := principal.dense_l zf L₀ pu p (below_refl_l L₀ hp np)
  obtain_dep ⟨t,td,tv⟩ := lift_below Z pr dp vp
  exact ⟨t,v,td,tv,va⟩

theoremₛ dense_rectangle (oD : Cond_order_d M D V D) (oE : Cond_order_d M E J E)
    (O : Cond_order_d M C H C) (grid : Grid_d M D V E J p q C H)
    (coords : Coords_d M C f g)
    (pf : Projection_d pairs C H D V f) (pg : Projection_d pairs C H E J g)
    (big : Regular_d M C H A R z) (alg : BooleanZF.Cba_d pairs A R z)
    (iy : Image_d M A f Y) (iu : Image_d M A g U) (hx : M.mem x A) (ne : x ≠ z) :
    ∃ y, M.mem y Y ∧ ∃ u, M.mem u U ∧ ∃ m, BooleanZF.Meet_d pairs A R y u m ∧
      m ≠ z ∧ ent m x R := by
  obtain_dep ⟨c,cx⟩ := nonempty_open Z big ne
  have ox := (big.1 x).mp hx
  have hc := (ox.1 c cx).1
  obtain_dep ⟨a,ha,ca⟩ := pf.1.2.2 c hc
  obtain_dep ⟨b,_,cb⟩ := pg.1.2.2 c hc
  obtain_dep ⟨y,hy,cy,firstCone⟩ := cylinder_cone Z oD pf big iy ca
  obtain_dep ⟨u,hu,cu,secondCone⟩ := cylinder_cone Z oE pg big iu cb
  have ya := ((iy y).mp hy).1
  have ua := ((iu u).mp hu).1
  obtain_dep ⟨m,meet⟩ := alg.meet y u ya ua
  have inter := ropen_meet_values_l zf big.1 big.2.2 alg.toBoolean_d ya ua meet
  have cm := (inter c).mpr ⟨cy,cu⟩
  refine ⟨y,hy,u,hu,m,meet,fun e => big.2.1 c (e ▸ cm),
    (big.2.2 m x).mpr ⟨meet.1,hx,?_⟩⟩
  intro t tm
  have om := (big.1 m).mp meet.1
  obtain ⟨ht,nt⟩ := om.1 t tm
  apply ox.2.2 t ht nt
  intro d dt
  obtain ⟨dy,du⟩ := (inter d).mp (om.2.1 t d ht dt tm)
  obtain_dep ⟨s,v,sd,sv,va⟩ := firstCone d dy
  have su := ((big.1 u).mp ua).2.1 d s dt.1 sd du
  obtain_dep ⟨l,w,ls,lw,wb⟩ := secondCone s su
  obtain_dep ⟨k,hk,lk⟩ := pf.1.2.2 l ls.1
  have ka := oD.trans k v a hk (pf.1.output_mem_of_pairMember sv) ha
    (pf.2.2.1 l s k v lk sv ls.2.2) va
  have lc := (grid.2 l c).mpr ⟨ls.1,hc,(coord (pair_of_coords coords lk lw)
    (pair_of_coords coords ca cb)).mpr ⟨ka,wb⟩⟩
  exact ⟨l,below_trans_l O dt.1 ls sd,ox.2.1 c l hc ⟨ls.1,ls.2.1,lc⟩ cx⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
