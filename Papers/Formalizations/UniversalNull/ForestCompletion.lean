import Formalizations.UniversalNull.ForestAction
import YesMetaZFC.SetTheory.Boolean.CompleteSyntax
import YesMetaZFC.Model.Forcing.Boolean.DenseCompletion

/-! The actual regular-open completion of the forest. Transport on regular
opens is by preimage. We can exchange the two input conditions instead
of identifying the order isomorphism with its inverse. -/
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

variable {K S z U W C A B : M.Domain}

section
variable (M : Structure.{u})
set_predicate Regular_d / regular_m (D V K S z) in M :=
  ⟪(∀ U, U ∈ K ↔ ropen_sat_l(D,V,D,U)) ∧ (∀ p, p ∉ z) ∧
    ∀ U W, entry_sat_l(U,W,S) ↔ U ∈ K ∧ W ∈ K ∧ U ⊆ W⟫
end

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate Lift_d / lift_m (D K S g h) in M using I :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(h,K,K) ∧
    (∀ U W, entry_sat_l(U,W,h) ↔ U ∈ K ∧ rpull_sat_l(D,D,g,U,W)) ∧
    ∀ U W X Y, entry_sat_l(U,X,h) → entry_sat_l(W,Y,h) →
      (entry_sat_l(U,W,S) ↔ entry_sat_l(X,Y,S))⟫

set_predicate Motion_d / motion_m (w P D V K S g h) in M using I :=
  ⟪(∃ f, swap_sat_l(w,f) ∧ transport_sat_l(w,P,D,V,f,g)) ∧ Lift_d(D,K,S,g,h)⟫

set_predicate Completion_d / completion_m () bound in M using I :=
  ⟪∀ w P T R b, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cond_order_sat_l(T,R,T) → b ∈ T → (∀ a ∈ T, entry_sat_l(a,b,R)) →
    ∃ X D V K S z, system_sat_l(w,P,X,T,R,b,D,V) ∧ cond_order_sat_l(D,V,D) ∧
      (∃ t ∈ D, ∀ p ∈ D, entry_sat_l(p,t,V)) ∧
      regular_sat_l(D,V,K,S,z) ∧ BooleanZF.cba_sat_l(K,S,z) ∧
      (∀ f, swap_sat_l(w,f) → ∃ g h, transport_sat_l(w,P,D,V,f,g) ∧ Lift_d(D,K,S,g,h)) ∧
      (∀ U ∈ K, ∀ W ∈ K, ¬ Formula.satisfies_extensionalEq_iff_eq(U,z) →
        ¬ Formula.satisfies_extensionalEq_iff_eq(W,z) →
        ∃ g h C m, Motion_d(w,P,D,V,K,S,g,h) ∧ entry_sat_l(U,C,h) ∧
          BooleanZF.meet_sat_d(K,S,C,W,m) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(m,z)) ∧
      ∀ U ∈ K, (∀ g h, Motion_d(w,P,D,V,K,S,g,h) → entry_sat_l(U,U,h)) →
        Formula.satisfies_extensionalEq_iff_eq(U,z) ∨ Formula.satisfies_extensionalEq_iff_eq(U,D)⟫
end

include Z in
theoremₛ dense_map (O : Cond_order_d M D V D) (aut : Aut_d M D V D g) :
    Dmap_d D V D D V D g := by
  have ne p (hp : M.mem p D) : p ≠ D := fun e => KP.mem_irrefl_d kp D (e ▸ hp)
  refine dmap_of_order_l O (fun p hp _ => aut.total p hp) ?_ aut.functional
    (fun p q s t ps qt => (aut.order p q s t ps qt).symm) ?_
  · intro p x px
    obtain ⟨hp,hx⟩ := aut.domain p x px
    exact ⟨⟨hp,ne p hp⟩,hx,ne x hx⟩
  intro x hx _
  obtain_dep ⟨p,px⟩ := aut.onto x hx
  exact ⟨p,x,px,O.refl x hx⟩

theoremₛ lift_motion (O : Cond_order_d M D V D) (reg : Regular_d M D V K S z)
    (aut : Aut_d M D V D g) : ∃ h, Lift_d pairs D K S g h := by
  have dm := dense_map Z O aut
  obtain_dep ⟨A,L,_,B,J,_,h,src,_,_,tgt,_,_,bij,_,read⟩ := dm.completion_l zf O O
  have eqA := Z.1.eq_of_same_members A K (fun x => (src x).trans (reg.1 x).symm)
  have eqB := Z.1.eq_of_same_members B K (fun x => (tgt x).trans (reg.1 x).symm)
  subst A B
  refine ⟨h,bij,read,?_⟩
  intro a b c d ac bd
  obtain ⟨ha,x⟩ := (read a c).mp ac
  obtain ⟨hb,y⟩ := (read b d).mp bd
  have hc := bij.1.1.output_mem_of_pairMember ac
  have hd := bij.1.1.output_mem_of_pairMember bd
  have law := x.order_l dm O y ((reg.1 a).mp ha) ((reg.1 b).mp hb)
  exact ⟨fun e => (reg.2.2 c d).mpr ⟨hc,hd,law.mpr ((reg.2.2 a b).mp e).2.2⟩,
    fun e => (reg.2.2 a b).mpr ⟨ha,hb,law.mp ((reg.2.2 c d).mp e).2.2⟩⟩

theoremₛ completion_in_model : Completion_d pairs := by
  intro w P T R b hw pw labels hb high
  obtain_dep ⟨X,D,V,t,sys,O,td,top,move,hom⟩ :=
    homogeneous_in_model Z w P T R b hw pw labels hb high
  obtain_dep ⟨K,S,z,fam,empty,ord,alg⟩ := ropen_completion_l zf O
  have reg : Regular_d M D V K S z := ⟨fam,empty,ord⟩
  have point U (ne : U ≠ z) : ∃ p, M.mem p U := by
    apply Classical.byContradiction
    intro no
    exact ne (Z.1.eq_of_same_members U z fun p =>
      ⟨fun hp => (no ⟨p,hp⟩).elim,fun hz => (empty p hz).elim⟩)
  have proper p (hp : M.mem p D) : p ≠ D := fun e => KP.mem_irrefl_d kp D (e ▸ hp)
  have hit U (hu : M.mem U K) (ne : U ≠ z) p (hp : M.mem p D) :
      ∃ g h a, Motion_d pairs w P D V K S g h ∧ Below_d M D V D a p ∧
        ∀ C, ent U C h → M.mem a C := by
    obtain_dep ⟨q,qu⟩ := point U ne
    have openU := (fam U).mp hu
    have hq := (openU.1 q qu).1
    obtain_dep ⟨f,g,s,r,sw,trans,ps,hr,rs,rq⟩ := hom p hp q hq
    have aut := as_automorphism Z trans
    obtain_dep ⟨h,lift⟩ := lift_motion Z O reg aut
    obtain_dep ⟨a,ar⟩ := aut.onto r hr
    have ha := (aut.domain a r ar).1
    have ru := openU.2.1 q r hq ⟨hr,proper r hr,rq⟩ qu
    refine ⟨g,h,a,⟨⟨f,sw,trans⟩,lift⟩,⟨ha,proper a ha,(aut.order a p r s ar ps).mpr rs⟩,?_⟩
    intro C uc
    exact (((lift.2.1 U C).mp uc).2 a).mpr ⟨ha,proper a ha,r,ar,ru⟩
  refine ⟨X,D,V,K,S,z,sys,O,⟨t,td,top⟩,reg,alg,?_,?_,?_⟩
  · intro f sw
    obtain_dep ⟨g,trans⟩ := move f sw
    obtain_dep ⟨h,lift⟩ := lift_motion Z O reg (as_automorphism Z trans)
    exact ⟨g,h,trans,lift⟩
  · intro U hu W hw' nu nw
    obtain_dep ⟨p,pw'⟩ := point W nw
    have openW := (fam W).mp hw'
    have hp := (openW.1 p pw').1
    obtain_dep ⟨g,h,a,motion,ap,law⟩ := hit U hu nu p hp
    obtain_dep ⟨C,hc,uc⟩ := motion.2.1.1.1.2.2 U hu
    obtain_dep ⟨m,meet⟩ := alg.meet C W hc hw'
    have am := (ropen_meet_values_l zf fam ord alg.toBoolean_d hc hw' meet a).mpr
      ⟨law C uc,openW.2.1 p a hp ap pw'⟩
    exact ⟨g,h,C,m,motion,uc,meet,fun e => empty a (e ▸ am)⟩
  intro U hu fixed
  by_cases nu : U = z
  · exact .inl nu
  have openU := (fam U).mp hu
  refine .inr (Z.1.eq_of_same_members U D fun q => ⟨fun qu => (openU.1 q qu).1,?_⟩)
  intro hq
  apply openU.2.2 q hq (proper q hq)
  intro p pq
  obtain_dep ⟨g,h,a,motion,ap,law⟩ := hit U hu nu p pq.1
  exact ⟨a,ap,law U (fixed g h motion)⟩

def completion : Sentence := ⟨completion_m,completion_m_freeClosed⟩

theoremₛ derives_completion : Derives ZFC completion := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (completion_sat_l J z.1 (ZFC.models_zf_l z) (⟨Fin.elim0,f⟩ : Env N 0)).mpr (completion_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
