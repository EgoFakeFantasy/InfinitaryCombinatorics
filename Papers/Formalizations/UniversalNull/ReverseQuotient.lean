import Formalizations.UniversalNull.PanelToGrid
import Formalizations.UniversalNull.KeyCount

/-! Reverse quotient at birth. The forest and its countable action
are constructed here. The target algebra still needs the two shared
factors, the indicated joins, and a countable action with fixed part U. -/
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {A B C E H J K Y U G S z F L W N O : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {I Q u v : M.Domain}


theoremₛ compare_quotient (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (left : BooleanZF.Cba_d pairs A R z) (nz : C ≠ z)
    (src : Action_d pairs A R G U) (small : M.CardinalLessOrEqual pairs G w)
    (compare : Compare_d pairs A R z C Y U G) (right : BooleanZF.Cba_d pairs B S z)
    (top : ∀ x, M.mem x B → ent x C S) (forest : Shared_d pairs A R B S z C Y)
    (label : Shared_d pairs A R B S z C U) (target : Action_d pairs B S H U)
    (count : M.CardinalLessOrEqual pairs H w)
    (joins : ∀ L, M.MemberSubset L Y → ∀ y, BooleanZF.Bsup_d pairs A R L y →
      BooleanZF.Bsup_d pairs B S L y) :
    ForcesPanel_d (M := M) w A R z U B S C := by
  obtain_dep ⟨T,F,h,agree,family,_,source,fn,law⟩ :=
    compare B S H right top forest label target joins
  have sf := count_translates Z small source
  obtain_dep ⟨L,sl,sat⟩ := saturate Z hw target family sf count
  have ca := label.1 C label.2.2.1
  have cb := label.2.1 C label.2.2.1
  obtain_dep ⟨f,hf,_⟩ := family.2.2 C ca nz
  obtain_dep ⟨g,hg,_⟩ := target.2.1 C cb
  obtain_dep ⟨k,hk,_⟩ := sat.2 f hf g hg
  refine force_panel Z enum onto hw left right label.1 cb nz top ⟨k,hk⟩ sl
    (fun _ hl => saturated_agrees Z left right src target agree source sat hl) ?_
  intro a ha
  obtain_dep ⟨x,_,ax⟩ := fn.2.2 a ha
  obtain_dep ⟨first,p,mix⟩ := law a x ax
  exact ⟨p,⟨mix.1,fun v hv => (shared_order Z left right label mix.1 hv).trans
    (mix.2.2.2 v hv)⟩,saturated_join Z right target family sat first mix⟩

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate ReverseQuotient_d / reverseQuotient_m () bound in M using K₀ :=
  ⟪∀ w P T S b E J, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cond_order_sat_l(T,S,T) → b ∈ T → (∀ a ∈ T, entry_sat_l(a,b,S)) →
    cond_order_sat_l(E,J,E) → (∃ a, a ∈ E) →
    ∃ X D V C H f g A R z Y U G,
      system_sat_l(w,P,X,T,S,b,D,V) ∧ cond_order_sat_l(D,V,D) ∧
      ordinaryAlgebra_sat_l(D,V,E,J,C,H,f,g,A,R,z,Y,U) ∧
      ¬ Formula.satisfies_extensionalEq_iff_eq(C,z) ∧ C ∈ Y ∧ C ∈ U ∧
      (∀ x ∈ A, entry_sat_l(x,C,R)) ∧ keyGroup_sat_l(w,P,z,C,H,A,R,G) ∧
      action_sat_l(A,R,G,U) ∧ pure_sat_l(A,R,z,Y,G,U) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(G,w) ∧
      ∀ B W K, BooleanZF.cba_sat_l(B,W,z) → (∀ x ∈ B, entry_sat_l(x,C,W)) →
        shared_sat_l(A,R,B,W,z,C,Y) → shared_sat_l(A,R,B,W,z,C,U) →
        action_sat_l(B,W,K,U) → Formula.satisfies_cardinalLessOrEqual_iff(K,w) →
        (∀ L, L ⊆ Y → ∀ y, BooleanZF.bsup_sat_l(A,R,L,y) → BooleanZF.bsup_sat_l(B,W,L,y)) →
        forcesPanel_sat_l(w,A,R,z,U,B,W,C) ∧ valuedGrid_sat_l(w,A,R,B,W,z,U,C)⟫
end

theoremₛ reverse_quotient_in_model (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ReverseQuotient_d pairs := by
  intro w P T S b E J hw pw labels hb high oE ex
  obtain_dep ⟨X,D,V,C,H,f,g,A,R,z,Y,U,G,sys,oD,ordinary,nz,cy,cu,top,group,act,pureA,compare⟩ :=
    at_birth_in_model Z w P T S b E J hw pw labels hb high oE ex
  have big := ordinary.2.2.2.2.2.1
  have left := ordinary.2.2.2.2.2.2.1
  have small := count_group Z hw sys ordinary.1 big group
  refine ⟨X,D,V,C,H,f,g,A,R,z,Y,U,G,sys,oD,ordinary,nz,cy,cu,top,group,act,pureA,small,?_⟩
  intro B W K right high' forest label target count joins
  have forced := compare_quotient Z enum onto hw left nz act small compare right high' forest label target count joins
  exact ⟨forced,panel_to_grid_in_model Z enum onto w A R B W z U C G K hw
    left right high' label act target forced⟩

def reverseQuotient : Sentence := ⟨reverseQuotient_m,reverseQuotient_m_freeClosed⟩

theoremₛ derives_reverseQuotient : Derives ZFC reverseQuotient := by
  apply Values.derive_on_countable_grounds
  intro N Z' enum onto η
  let K₀ := kpair_interpretation_l N Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
  exact (reverseQuotient_sat_l K₀ Z'.1 (ZFC.models_zf_l Z') η).mpr
    (reverse_quotient_in_model Z' enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
