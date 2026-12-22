import Formalizations.UniversalNull.Coordinates
import Formalizations.UniversalNull.ProductFixed

/-! Complete the two sides and the common restriction of the relative
product in one algebra. Nonzero intersections are detected by matching
the two projections of actual conditions. -/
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
set_predicate Matching_d / matching_m (p q f g x y) in M :=
  ⟪∃ c ∈ x, ∃ d ∈ y, ∃ a b i, entry_sat_l(c,a,f) ∧ entry_sat_l(d,b,g) ∧
    entry_sat_l(a,i,p) ∧ entry_sat_l(b,i,q)⟫
end

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate RectangleLaw_d / rectangleLaw_m (p q f g A R z Y U) in M using I :=
  ⟪(∀ x ∈ Y, ∀ y ∈ U, ∀ m, BooleanZF.meet_sat_d(A,R,x,y,m) →
      (¬ Formula.satisfies_extensionalEq_iff_eq(m,z) ↔ matching_sat_l(p,q,f,g,x,y))) ∧
    ∀ x ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) →
      ∃ y ∈ Y, ∃ u ∈ U, ∃ m, BooleanZF.meet_sat_d(A,R,y,u,m) ∧
        ¬ Formula.satisfies_extensionalEq_iff_eq(m,z) ∧ entry_sat_l(m,x,R)⟫

set_predicate Square_d / square_m () bound in M using I :=
  ⟪∀ D V E J I₀ T p q C H,
    cond_order_sat_l(D,V,D) → cond_order_sat_l(E,J,E) → cond_order_sat_l(I₀,T,I₀) →
    projection_sat_l(D,V,I₀,T,p) → projection_sat_l(E,J,I₀,T,q) →
    grid_sat_l(D,V,E,J,p,q,C,H) →
    ∃ f g r A R z Y U B, cond_order_sat_l(C,H,C) ∧
      projection_sat_l(C,H,D,V,f) ∧ projection_sat_l(C,H,E,J,g) ∧
      projection_sat_l(C,H,I₀,T,r) ∧ coords_sat_l(C,f,g) ∧
      composite_sat_l(f,p,r) ∧ composite_sat_l(g,q,r) ∧
      regular_sat_l(C,H,A,R,z) ∧ BooleanZF.cba_sat_l(A,R,z) ∧
      completed_sat_l(C,D,V,f,z,A,R,Y) ∧ completed_sat_l(C,E,J,g,z,A,R,U) ∧
      completed_sat_l(C,I₀,T,r,z,A,R,B) ∧
      (∀ W, W ∈ B ↔ W ∈ Y ∧ W ∈ U) ∧ RectangleLaw_d(p,q,f,g,A,R,z,Y,U)⟫
end

theoremₛ matching_iff (left : Projection_d pairs D V I₀ T p)
    (right : Projection_d pairs E J I₀ T q)
    (grid : Grid_d M D V E J p q C H) (coords : Coords_d M C f g)
    (big : Regular_d M C H A R z) (alg : BooleanZF.Cba_d pairs A R z)
    (iy : Image_d M A f Y) (iu : Image_d M A g U)
    (hx : M.mem x Y) (hy : M.mem y U) (meet : BooleanZF.Meet_d pairs A R x y m) :
    m ≠ z ↔ Matching_d M p q f g x y := by
  obtain ⟨xa,sx⟩ := (iy x).mp hx
  obtain ⟨ya,sy⟩ := (iu y).mp hy
  have inter := ropen_meet_values_l zf big.1 big.2.2 alg.toBoolean_d xa ya meet
  constructor
  · intro ne
    obtain_dep ⟨c,cm⟩ := nonempty_open Z big ne
    have hc := (((big.1 m).mp meet.1).1 c cm).1
    obtain_dep ⟨a,_,b,_,pair,i,ai,bi⟩ := (grid.1 c).mp hc
    obtain ⟨cx,cy⟩ := (inter c).mp cm
    exact ⟨c,cx,c,cy,a,b,i,(coords.1 c a).mpr ⟨hc,b,pair⟩,(coords.2 c b).mpr ⟨hc,a,pair⟩,ai,bi⟩
  rintro ⟨c,cx,d,dy,a,b,i,ca,db,ai,bi⟩
  obtain_dep ⟨t,pair⟩ := (pairs).total a b
  have ht := (grid.1 t).mpr ⟨a,left.1.input_mem_of_pairMember ai,b,
    right.1.input_mem_of_pairMember bi,pair,i,ai,bi⟩
  have tm := (inter t).mpr ⟨sx c t a ca ((coords.1 t a).mpr ⟨ht,b,pair⟩) cx,
    sy d t b db ((coords.2 t b).mpr ⟨ht,a,pair⟩) dy⟩
  exact fun e => big.2.1 t (e ▸ tm)

theoremₛ square_in_model : Square_d pairs := by
  intro D V E J I₀ T p q C H oD oE oI left right grid
  have O := order Z grid oD oE
  obtain_dep ⟨f,g,r,pf,pg,pr,coords,comp,comp'⟩ := common_coordinates Z left right grid
  obtain_dep ⟨A,R,z,fam,empty,ord,alg⟩ := ropen_completion_l zf O
  have big : Regular_d M C H A R z := ⟨fam,empty,ord⟩
  obtain_dep ⟨Y,firstMap,iy,_⟩ := complete_coordinate Z O oD pf big alg
  obtain_dep ⟨U,secondMap,iu,_⟩ := complete_coordinate Z O oE pg big alg
  obtain_dep ⟨B,baseMap,ib,_⟩ := complete_coordinate Z O oI pr big alg
  refine ⟨f,g,r,A,R,z,Y,U,B,O,pf,pg,pr,coords,comp,comp',big,alg,firstMap,secondMap,baseMap,
    ?_,fun _ hx _ hy _ meet => matching_iff Z left right grid coords big alg iy iu hx hy meet,
    fun _ => dense_rectangle Z oD oE O grid coords pf pg big alg iy iu⟩
  intro W
  rw [ib W,iy W,iu W,fibre_intersection Z left right grid coords comp comp']
  exact ⟨fun ⟨h,hf,hg⟩ => ⟨⟨h,hf⟩,h,hg⟩,fun ⟨⟨h,hf⟩,_,hg⟩ => ⟨h,hf,hg⟩⟩

def square : Sentence := ⟨square_m,square_m_freeClosed⟩

theoremₛ derives_square : Derives ZFC square := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (square_sat_l I z.1 (ZFC.models_zf_l z) (⟨Fin.elim0,f⟩ : Env N 0)).mpr
    (square_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
