import Formalizations.UniversalNull.Mixture

/-! Reverse positivity at birth. T records the Boolean values of membership
in the chosen ultrafilter. On a pure forest condition q these are the
ordinary forest truth values. Y here indexes a dense supply of pure
positive forest conditions in the prefix extension. It excludes zero.
Before removing a nontrivial prefix one would have to restrict to
conditions with full prefix projection. Initial_d only uses meet
preservation and does not imply preservation of complements. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A R B S z G H U Y T a : M.Domain}

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate Initial_d / initial_m (A R B S z G U Y T) in M using J :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(T,A,B) ∧ entry_sat_l(z,z,T) ∧
    (∀ u ∈ U, entry_sat_l(u,u,T)) ∧
    (∀ x y m i j k, entry_sat_l(x,i,T) → entry_sat_l(y,j,T) → entry_sat_l(m,k,T) →
      BooleanZF.meet_sat_d(A,R,x,y,m) → BooleanZF.meet_sat_d(B,S,i,j,k)) ∧
    (∀ x ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) →
      ∃ q ∈ Y, q ∈ A ∧ ∃ u ∈ U, ¬ Formula.satisfies_extensionalEq_iff_eq(u,z) ∧
        ∀ m, BooleanZF.meet_sat_d(A,R,q,u,m) → entry_sat_l(m,x,R)) ∧
    (∀ q ∈ Y, ∀ b ∈ B, (∀ y e, moves_sat_l(G,q,y) → entry_sat_l(y,e,T) → entry_sat_l(e,b,S)) →
      ∀ d ∈ B, entry_sat_l(d,b,S))⟫

set_predicate Translate_d / translate_m (A B g T f) in M using J :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,A,B) ∧
    ∀ a e, entry_sat_l(a,e,f) ↔ ∃ x, entry_sat_l(a,x,g) ∧ entry_sat_l(x,e,T)⟫

set_predicate Reverse_d / reverse_m () bound in M using J :=
  ⟪∀ A R B S z G H U Y T, BooleanZF.cba_sat_l(A,R,z) → BooleanZF.cba_sat_l(B,S,z) →
    action_sat_l(A,R,G,U) → action_sat_l(B,S,H,U) →
    (∀ u ∈ U, ∃ n ∈ U, BooleanZF.imp_sat_l(A,R,u,z,n) ∧ BooleanZF.imp_sat_l(B,S,u,z,n)) →
    Initial_d(A,R,B,S,z,G,U,Y,T) →
    ∃ F h, localFamily_sat_l(A,R,B,S,z,U,F) ∧
      (∀ g ∈ G, ∃ f ∈ F, Translate_d(A,B,g,T,f)) ∧
      (∀ f ∈ F, ∃ g ∈ G, Translate_d(A,B,g,T,f)) ∧
      Formula.satisfies_isFunctionFromTo_iff(h,A,B) ∧
      ∀ a e, entry_sat_l(a,e,h) → join_sat_l(B,S,F,a,e) ∧ ∃ p, mixed_sat_l(A,R,B,S,H,U,a,e,p)⟫
end

theoremₛ positive_translate (left : BooleanZF.Cba_d pairs A R z)
    (right : BooleanZF.Cba_d pairs B S z) (act : Action_d pairs A R G U)
    (init : Initial_d pairs A R B S z G U Y T) (ha : M.mem a A) (nz : a ≠ z) :
    ∃ x e, Moves_d pairs G a x ∧ ent x e T ∧ e ≠ z := by
  obtain ⟨fn,zero,fixed,cuts,rect,cover⟩ := init
  obtain_dep ⟨q,hq,qa,u,hu,un,below⟩ := rect a ha nz
  obtain ⟨ua,fix⟩ := (act.2.2.2.2 u).mp hu
  have ub := fn.output_mem_of_pairMember (fixed u hu)
  obtain_dep ⟨n,neg⟩ := right.imp u z ub right.bot_mem
  apply Classical.byContradiction
  intro no
  have bound : ent u n S := by
    apply cover q hq n neg.1 _ u ub
    intro y i move yi
    obtain_dep ⟨g,hg,qy⟩ := move
    obtain ⟨bij,mono⟩ := act.1 g hg
    obtain_dep ⟨x,hx,ax⟩ := bij.1.1.2.2 a ha
    obtain_dep ⟨e,he,xe⟩ := fn.2.2 x hx
    have ez : e = z := Classical.byContradiction fun ne => no ⟨x,e,⟨g,hg,ax⟩,xe,ne⟩
    have ya := fn.input_mem_of_pairMember yi
    obtain_dep ⟨m,meet⟩ := left.meet y u ya ua
    obtain_dep ⟨d,hd,dm⟩ := bij.2 m meet.1
    obtain ⟨my,mu⟩ := BooleanZF.meet_bounds_d pairs left.order meet
    obtain_dep ⟨k,mk⟩ := left.meet q u qa ua
    have dk := (mk.2 d hd).mpr
      ⟨(mono d q m y dm qy).mpr my,(mono d u m u dm (fix g hg)).mpr mu⟩
    have mx := (mono d a m x dm ax).mp (left.order.trans d k a hd mk.1 ha dk (below k mk))
    obtain_dep ⟨j,hj,mj⟩ := fn.2.2 m meet.1
    have je := (BooleanZF.meet_bounds_d pairs right.order
      (cuts m x m j e j mj xe mj (BooleanZF.meet_of_le_l pairs left.order meet.1 hx mx))).2
    exact (neg.adjoint_l pairs right.order (fn.output_mem_of_pairMember yi)
      (cuts y u m i u j yi (fixed u hu) mj meet)).mpr (ez ▸ je)
  exact un (right.toBoolean_d.disjoint_l pairs ub ub neg (right.order.refl u ub) bound)


theoremₛ translations (act : Action_d pairs A R G U)
    (fn : M.IsSetFunctionFromTo pairs T A B) :
    ∃ F, (∀ g, M.mem g G → ∃ f, M.mem f F ∧ Translate_d pairs A B g T f) ∧
      ∀ f, M.mem f F → ∃ g, M.mem g G ∧ Translate_d pairs A B g T f := by
  obtainₛ P,prod := ⟪A × B⟫ using pairs
  obtainₛ F,cut := ⟪f ∈ 𝒫(P) | ∃ g ∈ G, translate_sat_l(A,B,g,T,f)⟫ using pairs
  refine ⟨F,?_,fun f hf => ((cut f).mp hf).2⟩
  intro g hg
  have perm := (act.1 g hg).1.1.1
  obtainₛ f,map,read := ⟪a ∈ A ↦ e ∈ B | ∃ x, entry_sat_l(a,x,g) ∧ entry_sat_l(x,e,T)⟫ using pairs
  case total =>
    intro a ha
    obtain_dep ⟨x,hx,ax⟩ := perm.2.2 a ha
    obtain_dep ⟨e,_,xe⟩ := fn.2.2 x hx
    exact ⟨e,x,ax,xe⟩
  case unique =>
    rintro a _ e d ⟨x,ax,xe⟩ ⟨y,ay,yd⟩
    have eq := perm.1.2 a x y ax ay
    exact fn.1.2 y e d (eq ▸ xe) yd
  case bound =>
    rintro _ _ _ ⟨_,_,h⟩
    exact fn.output_mem_of_pairMember h
  have tr : Translate_d pairs A B g T f := by
    refine ⟨map,fun a e => (read a e).trans ⟨And.right,?_⟩⟩
    rintro ⟨x,ax,xe⟩
    exact ⟨perm.input_mem_of_pairMember ax,x,ax,xe⟩
  refine ⟨f,(cut f).mpr ⟨?_,g,hg,tr⟩,tr⟩
  intro v hv
  obtain_dep ⟨a,e,k⟩ := map.1.1 v hv
  have ae : ent a e f := ⟨v,k,hv⟩
  exact (prod v).mpr ⟨a,map.input_mem_of_pairMember ae,e,map.output_mem_of_pairMember ae,k⟩

theoremₛ reverse_in_model : Reverse_d pairs := by
  intro A R B S z G H U Y T left right act target neg init
  obtain_dep ⟨F,allMaps,onlyMaps⟩ := translations Z act init.1
  have family : LocalFamily_d pairs A R B S z U F := by
    refine ⟨fun u hu => ⟨((act.2.2.2.2 u).mp hu).1,neg u hu⟩,?_,?_⟩
    · intro f hf
      obtain_dep ⟨g,hg,map,read⟩ := onlyMaps f hf
      obtain ⟨bij,move⟩ := act.1 g hg
      refine ⟨map,?_,?_⟩
      · obtain_dep ⟨b,hb,zb⟩ := bij.1.1.2.2 z left.bot_mem
        obtain_dep ⟨c,hc,cz⟩ := bij.2 z left.bot_mem
        have bz := (move z c b z zb cz).mp (left.bot_le c hc)
        have eq := left.order.antisymm b z hb left.bot_mem bz (left.bot_le b hb)
        exact (read z z).mpr ⟨z,eq ▸ zb,init.2.1⟩
      intro u hu a e m t ae mt meet
      obtain_dep ⟨x,ax,xe⟩ := (read a e).mp ae
      obtain_dep ⟨y,my,yt⟩ := (read m t).mp mt
      apply init.2.2.2.1 x u y e u t xe (init.2.2.1 u hu) yt
      have uu := ((act.2.2.2.2 u).mp hu).2 g hg
      refine ⟨bij.1.1.output_mem_of_pairMember my,?_⟩
      intro i hi
      obtain_dep ⟨d,hd,di⟩ := bij.2 i hi
      exact (move d m i y di my).symm.trans ((meet.2 d hd).trans
        (and_congr (move d a i x di ax) (move d u i u di uu)))
    intro a ha nz
    obtain_dep ⟨x,e,⟨g,hg,ax⟩,xe,ne⟩ := positive_translate Z left right act init ha nz
    obtain_dep ⟨f,hf,_,read⟩ := allMaps g hg
    exact ⟨f,hf,e,(read a e).mpr ⟨x,ax,xe⟩,ne⟩
  obtain_dep ⟨h,law⟩ := family_law Z A R B S z H U F left right target family
  exact ⟨F,h,family,allMaps,onlyMaps,law⟩

def reverseLaw : Sentence := ⟨reverse_m,reverse_m_freeClosed⟩

theoremₛ derives_reverseLaw : Derives ZFC reverseLaw := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (reverse_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (reverse_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
