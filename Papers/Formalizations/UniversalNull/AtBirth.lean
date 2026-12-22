import Formalizations.UniversalNull.KeyGroup

/-! The ordinary product used at birth, after passing to the prefix
extension. Only the comparison with a second algebra uses extra data. -/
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

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate Compare_d / compare_m (A R z C Y U G) in M using I :=
  ⟪∀ B S H, BooleanZF.cba_sat_l(B,S,z) → (∀ x ∈ B, entry_sat_l(x,C,S)) →
    shared_sat_l(A,R,B,S,z,C,Y) → shared_sat_l(A,R,B,S,z,C,U) →
    action_sat_l(B,S,H,U) →
    (∀ L, L ⊆ Y → ∀ y, BooleanZF.bsup_sat_l(A,R,L,y) → BooleanZF.bsup_sat_l(B,S,L,y)) →
    ∃ T F h, agreement_sat_l(A,R,B,S,z,Y,U,T) ∧ localFamily_sat_l(A,R,B,S,z,U,F) ∧
      (∀ g ∈ G, ∃ f ∈ F, translate_sat_l(A,B,g,T,f)) ∧
      (∀ f ∈ F, ∃ g ∈ G, translate_sat_l(A,B,g,T,f)) ∧
      Formula.satisfies_isFunctionFromTo_iff(h,A,B) ∧
      ∀ a e, entry_sat_l(a,e,h) → join_sat_l(B,S,F,a,e) ∧ ∃ p, mixed_sat_l(A,R,B,S,H,U,a,e,p)⟫

set_predicate AtBirth_d / atBirth_m () bound in M using I :=
  ⟪∀ w P T S b E J, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cond_order_sat_l(T,S,T) → b ∈ T → (∀ a ∈ T, entry_sat_l(a,b,S)) →
    cond_order_sat_l(E,J,E) → (∃ a, a ∈ E) →
    ∃ X D V C H f g A R z Y U G,
      system_sat_l(w,P,X,T,S,b,D,V) ∧ cond_order_sat_l(D,V,D) ∧
      ordinaryAlgebra_sat_l(D,V,E,J,C,H,f,g,A,R,z,Y,U) ∧
      ¬ Formula.satisfies_extensionalEq_iff_eq(C,z) ∧ C ∈ Y ∧ C ∈ U ∧
      (∀ x ∈ A, entry_sat_l(x,C,R)) ∧ keyGroup_sat_l(w,P,z,C,H,A,R,G) ∧
      action_sat_l(A,R,G,U) ∧ pure_sat_l(A,R,z,Y,G,U) ∧ Compare_d(A,R,z,C,Y,U,G)⟫
end

theoremₛ at_birth_in_model : AtBirth_d pairs := by
  rintro w P T S b E J hw pw labels hb high oE ⟨a,ha⟩
  obtain_dep ⟨X,D,V,t,sys,oD,td,_,_,hom⟩ :=
    homogeneous_in_model Z w P T S b hw pw labels hb high
  obtain_dep ⟨C,H,f,g,A,R,z,Y,U,ordinary⟩ :=
    ordinary_in_model Z D V E J oD oE ⟨t,td⟩ ⟨a,ha⟩
  have constructed := ordinary
  obtain ⟨plain,O,_,_,coords,big,alg,fst,snd,prod⟩ := ordinary
  obtain_dep ⟨_,_,_,_,_,map₁⟩ := fst
  obtain_dep ⟨_,_,_,_,_,map₂⟩ := snd
  have iy : Image_d M A f Y := map₁.2.2.2.2.1
  have iu : Image_d M A g U := map₂.2.2.2.2.1
  obtain_dep ⟨G,group⟩ := key_group Z w P z C H A R
  obtain_dep ⟨K,act⟩ := key_action Z hw plain O big group
  have stable := forest_stable Z sys plain coords group iy
  have pureF : Pure_d pairs A R z Y G K :=
    ⟨stable,forest_trivial Z plain oE O coords big group iy act hom⟩
  have sub := label_fixed Z coords big group act iu
  have eq := product_fixed_in_model Z A R z Y U G K alg act map₁.2.2.2.2.2 map₂.2.2.2.2.2
    sub pureF prod
  subst K
  obtain_dep ⟨c,pair⟩ := (pairs).total t a
  have hc := (plain.1 c).mpr ⟨t,td,a,ha,pair⟩
  have nz : C ≠ z := fun e => big.2.1 c (e ▸ hc)
  have ca := (big.1 C).mpr ⟨fun x hx => ⟨hx,proper Z hx⟩,fun _ _ _ h _ => h.1,
    fun _ h _ _ => h⟩
  have top x (hx : M.mem x A) := (big.2.2 x C).mpr
    ⟨hx,ca,fun d dx => (((big.1 x).mp hx).1 d dx).1⟩
  refine ⟨X,D,V,C,H,f,g,A,R,z,Y,U,G,sys,oD,constructed,nz,
    (iy C).mpr ⟨ca,fun _ d _ _ dp _ => ((coords.1 d _).mp dp).1⟩,
    (iu C).mpr ⟨ca,fun _ d _ _ dp _ => ((coords.2 d _).mp dp).1⟩,top,group,act,pureF,?_⟩
  intro B V' H' right high' forest label target joins
  obtain_dep ⟨τ,_,F,h,agree,_,_,result⟩ :=
    realization_in_model Z A R B V' z C Y U G H' alg right nz high' forest label prod act target
      ⟨stable,joins⟩
  exact ⟨τ,F,h,agree,result⟩

def atBirth : Sentence := ⟨atBirth_m,atBirth_m_freeClosed⟩

theoremₛ derives_atBirth : Derives ZFC atBirth := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (atBirth_sat_l I z.1 (ZFC.models_zf_l z) (⟨Fin.elim0,f⟩ : Env N 0)).mpr
    (at_birth_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
