import Formalizations.UniversalNull.Support

/-! A family of local supports, followed by orbit saturation. No member
of the family has to be strictly positive on every positive input. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A R B S z G U F a e p v : M.Domain}

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate LocalFamily_d / localFamily_m (A R B S z U F) in M using J :=
  ⟪(∀ u ∈ U, u ∈ A ∧ ∃ n ∈ U, BooleanZF.imp_sat_l(A,R,u,z,n) ∧
    BooleanZF.imp_sat_l(B,S,u,z,n)) ∧
    (∀ f ∈ F, Formula.satisfies_isFunctionFromTo_iff(f,A,B) ∧ entry_sat_l(z,z,f) ∧
      ∀ u ∈ U, ∀ a e m t, entry_sat_l(a,e,f) → entry_sat_l(m,t,f) →
        BooleanZF.meet_sat_d(A,R,a,u,m) → BooleanZF.meet_sat_d(B,S,e,u,t)) ∧
    ∀ a ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(a,z) →
      ∃ f ∈ F, ∃ t, entry_sat_l(a,t,f) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(t,z)⟫

set_predicate Join_d / join_m (B S F a e) in M using J :=
  ⟪∃ D, (∀ t, t ∈ D ↔ ∃ f ∈ F, entry_sat_l(a,t,f)) ∧ BooleanZF.bsup_sat_l(B,S,D,e)⟫

set_predicate FamilyLaw_d / familyLaw_m () bound in M using J :=
  ⟪∀ A R B S z G U F, BooleanZF.cba_sat_l(A,R,z) → BooleanZF.cba_sat_l(B,S,z) →
    action_sat_l(B,S,G,U) → LocalFamily_d(A,R,B,S,z,U,F) →
    ∃ h, Formula.satisfies_isFunctionFromTo_iff(h,A,B) ∧
    ∀ a e, entry_sat_l(a,e,h) → Join_d(B,S,F,a,e) ∧ ∃ p, mixed_sat_l(A,R,B,S,G,U,a,e,p)⟫
end

theoremₛ join_exists (alg : BooleanZF.Cba_d pairs B S z)
    (family : LocalFamily_d pairs A R B S z U F) (a : M.Domain) :
    ∃ e, Join_d pairs B S F a e := by
  obtainₛ D,cut := ⟪t ∈ B | ∃ f ∈ F, entry_sat_l(a,t,f)⟫
  obtain_dep ⟨e,sup⟩ := alg.sup D (fun x hx => ((cut x).mp hx).1)
  refine ⟨e,D,?_,sup⟩
  intro x
  refine (cut x).trans ⟨And.right,?_⟩
  rintro ⟨f,hf,ax⟩
  exact ⟨(family.2.1 f hf).1.output_mem_of_pairMember ax,f,hf,ax⟩

/-- Test against a fixed element by taking its complement inside the base.
The support witnessing positivity may depend on the cut of a. -/
theoremₛ join_test (left : BooleanZF.Cba_d pairs A R z) (right : BooleanZF.Cba_d pairs B S z)
    (act : Action_d pairs B S G U) (family : LocalFamily_d pairs A R B S z U F)
    (ha : M.mem a A) (joined : Join_d pairs B S F a e) (hv : M.mem v U) :
    ent e v S ↔ ent a v R := by
  obtain_dep ⟨D,read,sup⟩ := joined
  obtain_dep ⟨va,n,hn,negA,negB⟩ := family.1 v hv
  have vb := ((act.2.2.2.2 v).mp hv).1
  obtain_dep ⟨m,meet⟩ := left.meet a n ha negA.1
  have key := left.toBoolean_d.neg_test_l pairs ha va negA meet
  constructor
  · intro ev
    apply key.mpr
    apply Classical.byContradiction
    intro ne
    obtain_dep ⟨f,hf,t,mt,nz⟩ := family.2.2 m meet.1 ne
    obtain ⟨fn,_,cuts⟩ := family.2.1 f hf
    obtain_dep ⟨x,hx,ax⟩ := fn.2.2 a ha
    have xv := right.order.trans x e v hx sup.1 vb
      (sup.2.1 x ((read x).mpr ⟨f,hf,ax⟩)) ev
    exact nz ((right.toBoolean_d.neg_test_l pairs hx vb negB
      (cuts n hn a x m t ax mt meet)).mp xv)
  intro av
  apply sup.2.2 v vb
  intro x hx
  obtain_dep ⟨f,hf,ax⟩ := (read x).mp hx
  obtain ⟨fn,zero,cuts⟩ := family.2.1 f hf
  have mz := key.mp av
  subst m
  exact (right.toBoolean_d.neg_test_l pairs (fn.output_mem_of_pairMember ax) vb negB
    (cuts n hn a x z z ax zero meet)).mpr rfl

theoremₛ family_law : FamilyLaw_d pairs := by
  intro A R B S z G U F left right act family
  obtainₛ h,fn,law := ⟪a ∈ A ↦ e ∈ B | join_sat_l(B,S,F,a,e)⟫ using pairs
  case total => exact fun a _ => join_exists Z right family a
  case unique =>
    rintro a _ x y ⟨D,d,s⟩ ⟨E,i,t⟩
    exact right.order.antisymm x y s.1 t.1
      (s.2.2 y t.1 (fun b hb => t.2.1 b ((i b).mpr ((d b).mp hb))))
      (t.2.2 x s.1 (fun b hb => s.2.1 b ((d b).mpr ((i b).mp hb))))
  case bound =>
    rintro a e _ ⟨D,_,s⟩
    exact s.1
  refine ⟨h,fn,?_⟩
  intro a e ae
  obtain ⟨ha,joined⟩ := (law a e).mp ae
  obtain_dep ⟨p,hp,orb,least⟩ := orbit_projection Z right act (fn.output_mem_of_pairMember ae)
  exact ⟨joined,p,hp,ha,orb,fun v hv =>
    (least v hv).trans (join_test Z left right act family ha joined hv)⟩

def familyLaw : Sentence := ⟨familyLaw_m,familyLaw_m_freeClosed⟩

theoremₛ derives_familyLaw : Derives ZFC familyLaw := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (familyLaw_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (family_law z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Support
