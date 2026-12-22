import Formalizations.UniversalNull.FibreState
import Formalizations.UniversalNull.ForcedPanel

/-! Identify the surviving conditions in the two presentations of
the quotient. Only the old finite operations are used on A and B. -/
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



theoremₛ projected_filter (alg : Algebra_d pairs B S z) (sub : M.MemberSubset U B)
    (pos : PositivePart_d M B S z E J) (base : PositivePart_d M U S z I T)
    (read : ∀ e i, ent e i q ↔ M.mem e E ∧ Ceiling_d M S U e i)
    (filter : FactorFilter_d M E J G) (hi : M.mem i I) :
    M.mem i G ↔ ∃ e, M.mem e G ∧ ∃ j, ent e j q ∧ ent j i T := by
  obtain ⟨iu,nz⟩ := (base.1 i).mp hi
  have ie := (pos.1 i).mpr ⟨sub i iu,nz⟩
  refine ⟨fun h => ⟨i,h,i,(read i i).mpr ⟨ie,iu,fun _ _ => Iff.rfl⟩,
    (base.2 i i).mpr ⟨hi,hi,alg.1 i (sub i iu)⟩⟩,?_⟩
  rintro ⟨e,eg,j,ej,ji⟩
  obtain ⟨he,ju,least⟩ := (read e j).mp ej
  have le := (least i iu).mp ((base.2 j i).mp ji).2.2
  exact filter.2.2.1 e eg i ie ((pos.2 e i).mpr ⟨he,ie,le⟩)

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate ProductProbability_d / productProbability_m (w A R B S z U G) in M using K₀ :=
  ⟪∀ D V E J I T p q C H, positivePart_sat_l(A,R,z,D,V) →
    positivePart_sat_l(B,S,z,E,J) → positivePart_sat_l(U,S,z,I,T) →
    cond_order_sat_l(D,V,D) → cond_order_sat_l(E,J,E) → cond_order_sat_l(I,T,I) →
    projection_sat_l(D,V,I,T,p) → projection_sat_l(E,J,I,T,q) →
    (∀ a i, entry_sat_l(a,i,p) ↔ a ∈ D ∧ ceiling_sat_l(R,U,a,i)) →
    (∀ e i, entry_sat_l(e,i,q) ↔ e ∈ E ∧ ceiling_sat_l(S,U,e,i)) →
    grid_sat_l(D,V,E,J,p,q,C,H) → factorFilter_sat_l(E,J,G) →
    ∃ X Q F W K L t f, fibreOrders_sat_l(D,E,C,p,q,T,G,X,Q,F) ∧
      cond_order_sat_l(X,H,C) ∧ restricted_sat_l(Q,V,W) ∧ cond_order_sat_l(Q,W,Q) ∧
      regular_sat_l(Q,W,K,L,t) ∧ BooleanZF.cba_sat_l(K,L,t) ∧
      probability_sat_l(w,K,L,t,f) ∧ valuedPull_sat_l(w,X,H,C,F,K,L,t,f)⟫

set_predicate QuotientTransfer_d / quotientTransfer_m () bound in M using K₀ :=
  ⟪∀ w A R B S z U G, Formula.satisfies_isOmega_iff(w) →
    algebra_sat_l(A,R,z) → algebra_sat_l(B,S,z) → z ∈ U → U ⊆ A → U ⊆ B →
    sampledQuotient_sat_l(w,A,R,z,U,G) → ProductProbability_d(w,A,R,B,S,z,U,G)⟫
end

theoremₛ quotient_transfer_in_model : QuotientTransfer_d pairs := by
  intro w A R B S z U G hw left right zu ua ub sample
  intro D V E J I T p q C H pos pos' base od oe oi proj proj' read read' grid filter
  obtain_dep ⟨X,Y,F,parts,ox,transport⟩ :=
    fibre_state_in_model Z w D V E J I T p q C H G hw od oe oi proj proj' grid filter
  obtain_dep ⟨Q,_,_,_,_,domain,_,_,_,_,_,_,_,W,K,L,t,_,_,f,res,ow,reg,big,_,_,_,_,prob,_⟩ := sample
  have test i hi := projected_filter Z right ub pos' base read' filter (i := i) hi
  have eq : Y = Q := by
    apply Z.1.eq_of_same_members
    intro a
    apply ((parts.2.1 a).trans _).trans (domain a).symm
    constructor
    · rintro ⟨ad,i,ai,hit⟩
      exact ⟨((pos.1 a).mp ad).1,i,(test i (proj.1.output_mem_of_pairMember ai)).mpr hit,
        ((read a i).mp ai).2⟩
    rintro ⟨ha,i,ig,least⟩
    have ne : a ≠ z := by
      intro az
      subst a
      have iz := (least.2 z zu).mpr (left.1 z (ua z zu))
      have eq := left.2.2.1 i (ua i least.1) z (ua z zu) iz (left.2.2.2.2.1 i (ua i least.1))
      exact ((pos'.1 i).mp (filter.1 i ig)).2 eq
    have ad := (pos.1 a).mpr ⟨ha,ne⟩
    have ai := (read a i).mpr ⟨ad,least⟩
    exact ⟨ad,i,ai,(test i (proj.1.output_mem_of_pairMember ai)).mp ig⟩
  subst Y
  have qd a (ha : M.mem a Q) := ((parts.2.1 a).mp ha).1
  have order : Restricted_d M Q V W := by
    intro a b
    rw [res a b]
    exact and_congr_right fun ha => and_congr_right fun hb =>
      ⟨fun ab => (pos.2 a b).mpr ⟨qd a ha,qd b hb,ab⟩,fun ab => ((pos.2 a b).mp ab).2.2⟩
  exact ⟨X,Q,F,W,K,L,t,f,parts,ox,order,ow,reg,big,prob,transport W K L t f order ow reg big prob⟩

def quotientTransfer : Sentence := ⟨quotientTransfer_m,quotientTransfer_m_freeClosed⟩

theoremₛ derives_quotientTransfer : Derives ZFC quotientTransfer := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (quotientTransfer_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (quotient_transfer_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
