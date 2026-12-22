import Formalizations.UniversalNull.DiagonalRectangle

/-! Matching both ways transports the least regular open containing the
rectangles. The induced Boolean map is itself a pullback. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {Q f' g' : M.Domain}
variable {A' T' t' s' q' : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
  (ord : Cond_order_d M B R B)
local_alias "Ext" => extension_l M zf B R B
variable (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)
variable (hw : M.IsOmega w) (py : pow P w) (twin : Twin_d pairs w P f r)
    (cf : Check_d M b f d) (named : NamedSpatial_d M B R A T d H)
    (ck : Check_d M b w k) (cx : Check_d M b X i) (cy : Check_d M b Y j)
    (cl : Clopen_d M w P X) (pre : Pre_d M P f X Y)
include enum onto ord top names hw py twin cf named ck cx cy cl pre in

theoremₛ diagonal_event (pool : Name_pool_d M B A t W) (step : Two_step_d M B R B b A T W C S)
    (aut : Aut_d M B R B g) (fixed : ent b b g) (reg : Forest.Regular_d M C S D V z)
    (act : Diagonal_d pairs B R C g H D V h)
    (ev : Event_d M B R A C D k i E) (ev' : Event_d M B R A C D k j F) : ent F E h := by
  have motion := spatial_motion Z enum onto ord names named
  obtain_dep ⟨L,hl,fl⟩ := act.1.1.1.2.2 F ev'.1
  obtain_dep ⟨J,hj,je⟩ := act.1.2 E ev.1
  have el : M.MemberSubset E L := by
    apply ev.2.2 L hl
    intro x hx p s xp good
    obtain_dep ⟨y,hy,xy⟩ := match_forward Z enum onto ord top names pool step aut motion hx
    obtain_dep ⟨q,u,yq,_⟩ := (step.conditions y).mp hy
    have law := match_rect Z enum onto ord top names hw py twin cf named ck cx cy cl pre
      step aut fixed xy xp yq
    exact (((act.2.2 F L).mp fl).2.2 x y xy).mpr (ev'.2.1 y hy q u yq (law.mp good))
  have fj : M.MemberSubset F J := by
    apply ev'.2.2 J hj
    intro y hy q u yq good
    obtain_dep ⟨x,xy⟩ := match_backward Z enum onto ord top names pool step aut motion hy
    have hx := xy.1
    obtain_dep ⟨p,s,xp,_⟩ := (step.conditions x).mp hx
    have law := match_rect Z enum onto ord top names hw py twin cf named ck cx cy cl pre
      step aut fixed xy xp yq
    exact (((act.2.2 J E).mp je).2.2 x y xy).mp (ev.2.1 x hx p s xp (law.mpr good))
  have le := ((reg.2.2 L E).mp ((act.2.1 F J L E fl je).mp
    ((reg.2.2 F J).mpr ⟨ev'.1,hj,fj⟩))).2.2
  exact (Z.1.eq_of_same_members L E fun x => ⟨le x,el x⟩) ▸ fl

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate DiagonalEvents_d / diagonalEvents_m () bound in M using K₀ :=
  ⟪∀ w P f r B R b A T t W C S D V z g,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    admissible_sat_l(w,P,f,r) → cond_order_sat_l(B,R,B) → b ∈ B →
    (∀ p ∈ B, entry_sat_l(p,b,R)) → factorNames_sat_l(B,R,A,T,t) →
    name_pool_sat_l(B,A,t,W) → two_step_sat_l(B,R,B,b,A,T,W,C,S) →
    cond_order_sat_l(C,S,C) → Forest.regular_sat_l(C,S,D,V,z) → aut_sat_l(B,R,B,g) →
    entry_sat_l(b,b,g) → ∃ d H h, check_sat_l(b,f,d) ∧ namedSpatial_sat_l(B,R,A,T,d,H) ∧
      diagonal_sat_l(B,R,C,g,H,D,V,h) ∧ ∀ X Y k i j E F,
        CantorMass.clopen_sat_l(w,P,X) → pre_sat_l(P,f,X,Y) →
        check_sat_l(b,w,k) → check_sat_l(b,X,i) → check_sat_l(b,Y,j) →
        event_sat_l(B,R,A,C,D,k,i,E) → event_sat_l(B,R,A,C,D,k,j,F) → entry_sat_l(F,E,h)⟫

include enum onto in
theoremₛ diagonalEvents_in_model : DiagonalEvents_d pairs := by
  intro w P f r B R b A T t W C S D V z g hw py a ord hb top names pool step big reg aut fixed
  obtain_dep ⟨d,H,h,cf,_,named,_,act⟩ := spatialLift_in_model Z enum onto w P f r B R b A T t W C S
    D V z g hw py a ord hb top names pool step big reg aut
  refine ⟨d,H,h,cf,named,act,?_⟩
  intro X Y k i j E F cl pre ck cx cy ev ev'
  exact diagonal_event Z enum onto ord top names hw py a.1 cf named ck cx cy cl pre
    pool step aut fixed reg act ev ev'

def diagonalEvents : Sentence := ⟨diagonalEvents_m,diagonalEvents_m_freeClosed⟩

theoremₛ derives_diagonalEvents : Derives ZFC diagonalEvents := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact (diagonalEvents_sat_l I₀ z.1 (ZFC.models_zf_l z) η).mpr (diagonalEvents_in_model z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
