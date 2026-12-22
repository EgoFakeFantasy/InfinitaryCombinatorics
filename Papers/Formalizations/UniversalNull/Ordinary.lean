import Formalizations.UniversalNull.Square

/-! Specializing relative rectangles to the one-point base. -/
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

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {I₀ : M.Domain}

theoremₛ to_one (O : Cond_order_d M D V D) (hx : M.mem x D)
    (one : ∀ a, M.mem a I₀ ↔ a = i) (ii : ent i i T) :
    ∃ p, Projection_d pairs D V I₀ T p ∧ ∀ d, M.mem d D → ent d i p := by
  obtainₛ p,fn,read := ⟪d ∈ D ↦ j ∈ I₀ | j = i⟫ using pairs
  have all d (hd : M.mem d D) := (read d i).mpr ⟨hd,rfl⟩
  refine ⟨p,⟨fn,?_,?_,?_⟩,all⟩
  · intro a ha
    exact ⟨x,hx,((one a).mp ha).symm ▸ all x hx⟩
  · intro a b u v au bv _
    rw [((read a u).mp au).2,((read b v).mp bv).2]
    exact ii
  intro a u au v hv _
  have ha := fn.input_mem_of_pairMember au
  exact ⟨a,ha,O.refl a ha,((one v).mp hv).symm ▸ all a ha⟩

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate Ordinary_d / ordinary_m (D V E J C H) in M using I :=
  ⟪Formula.satisfies_isCartesianProduct_iff(C,D,E) ∧
    ∀ c d, entry_sat_l(c,d,H) ↔ c ∈ C ∧ d ∈ C ∧ coordinate_sat_l(V,J,c,d)⟫

set_predicate OrdinaryAlgebra_d / ordinaryAlgebra_m (D V E J C H f g A R z Y U) in M using I :=
  ⟪Ordinary_d(D,V,E,J,C,H) ∧ cond_order_sat_l(C,H,C) ∧
    projection_sat_l(C,H,D,V,f) ∧ projection_sat_l(C,H,E,J,g) ∧ coords_sat_l(C,f,g) ∧
    regular_sat_l(C,H,A,R,z) ∧ BooleanZF.cba_sat_l(A,R,z) ∧
    completed_sat_l(C,D,V,f,z,A,R,Y) ∧ completed_sat_l(C,E,J,g,z,A,R,U) ∧
    product_sat_l(A,R,z,Y,U)⟫

set_predicate OrdinaryProduct_d / ordinaryProduct_m () bound in M using I :=
  ⟪∀ D V E J, cond_order_sat_l(D,V,D) → cond_order_sat_l(E,J,E) →
    (∃ x, x ∈ D) → (∃ y, y ∈ E) →
    ∃ C H f g A R z Y U, OrdinaryAlgebra_d(D,V,E,J,C,H,f,g,A,R,z,Y,U)⟫
end

theoremₛ ordinary_in_model : OrdinaryProduct_d pairs := by
  rintro D V E J oD oE ⟨x,hx⟩ ⟨y,hy⟩
  obtainₛ I₀,one := ⟪{x}⟫
  obtainₛ T,cart := ⟪I₀ × I₀⟫ using pairs
  have all a b (ha : M.mem a I₀) (hb : M.mem b I₀) : ent a b T := by
    obtain_dep ⟨c,pair⟩ := (pairs).total a b
    exact ⟨c,pair,(cart c).mpr ⟨a,ha,b,hb,pair⟩⟩
  have oI : Cond_order_d M I₀ T I₀ := by
    refine ⟨fun a ha => all a a ha ha,fun a _ b ha _ hb _ _ => all a b ha hb,?_⟩
    rintro a _ ⟨c,pair,hc⟩
    obtain_dep ⟨d,_,e,he,pair'⟩ := (cart c).mp hc
    exact (proper Z he (kpair_injective_l M pair' pair).2).elim
  have xx := all x x ((one x).mpr rfl) ((one x).mpr rfl)
  obtain_dep ⟨p,left,lp⟩ := to_one Z oD hx one xx
  obtain_dep ⟨q,right,rq⟩ := to_one Z oE hy one xx
  obtain_dep ⟨C,H,grid⟩ := make_grid Z D V E J p q
  have plain : Ordinary_d pairs D V E J C H := by
    refine ⟨fun c => (grid.1 c).trans ⟨?_,?_⟩,grid.2⟩
    · rintro ⟨a,ha,b,hb,pair,_⟩
      exact ⟨a,ha,b,hb,pair⟩
    rintro ⟨a,ha,b,hb,pair⟩
    exact ⟨a,ha,b,hb,pair,x,lp a ha,rq b hb⟩
  obtain_dep ⟨f,g,r,A,R,z,Y,U,B,O,pf,pg,_,coords,_,_,big,alg,fst,snd,_,_,law⟩ :=
    square_in_model Z D V E J I₀ T p q C H oD oE oI left right grid
  refine ⟨C,H,f,g,A,R,z,Y,U,plain,O,pf,pg,coords,big,alg,fst,snd,?_,law.2⟩
  intro v hv w hw vn wn m meet
  obtain_dep ⟨c,cv⟩ := nonempty_open Z big vn
  obtain_dep ⟨d,dw⟩ := nonempty_open Z big wn
  obtain_dep ⟨_,_,_,_,_,map₁⟩ := fst
  obtain_dep ⟨_,_,_,_,_,map₂⟩ := snd
  have va := map₁.2.2.2.2.2.1 v hv
  have wa := map₂.2.2.2.2.2.1 w hw
  obtain_dep ⟨a,ha,ca⟩ := pf.1.2.2 c (((big.1 v).mp va).1 c cv).1
  obtain_dep ⟨b,hb,db⟩ := pg.1.2.2 d (((big.1 w).mp wa).1 d dw).1
  exact (law.1 v hv w hw m meet).mpr ⟨c,cv,d,dw,a,b,x,ca,db,lp a ha,rq b hb⟩

def ordinaryProduct : Sentence := ⟨ordinaryProduct_m,ordinaryProduct_m_freeClosed⟩

theoremₛ derives_ordinaryProduct : Derives ZFC ordinaryProduct := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (ordinaryProduct_sat_l I z.1 (ZFC.models_zf_l z) (⟨Fin.elim0,f⟩ : Env N 0)).mpr (ordinary_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
