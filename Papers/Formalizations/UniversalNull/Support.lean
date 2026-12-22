import Formalizations.UniversalNull.Main
import YesMetaZFC.SetTheory.Boolean.CompleteSyntax

/-! The Boolean support calculation of the two quotient arguments.
The support map need not preserve intersections outside the common algebra.
The join is taken over a set of the model, not over an external orbit. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Moves_d / moves_m (G e x) in M using J :=
  ⟪∃ g ∈ G, Formula.satisfies_orderedPairMem_iff(e,x,g)⟫

/-- Only reflexivity, symmetry and transitivity of reachability are needed
from the group laws. All maps must be order automorphisms. -/
set_predicate Action_d / action_m (B S G U) in M using J :=
  ⟪(∀ g ∈ G, Formula.satisfies_isBijectionFromTo_iff(g,B,B) ∧
      ∀ x y v t, Formula.satisfies_orderedPairMem_iff(x,v,g) →
        Formula.satisfies_orderedPairMem_iff(y,t,g) →
        (Formula.satisfies_orderedPairMem_iff(x,y,S) ↔ Formula.satisfies_orderedPairMem_iff(v,t,S))) ∧
    (∀ x ∈ B, Moves_d(G,x,x)) ∧
    (∀ x y, Moves_d(G,x,y) → Moves_d(G,y,x)) ∧
    (∀ x y v, Moves_d(G,x,y) → Moves_d(G,y,v) → Moves_d(G,x,v)) ∧
    (∀ v, v ∈ U ↔ v ∈ B ∧ ∀ g ∈ G, Formula.satisfies_orderedPairMem_iff(v,v,g))⟫

/-- F(a) is the Boolean value of positive mass after the first mixture.
Its two support laws concern zero and restriction to a common event.
The two algebras are presented with the same zero and literal inclusions of U. -/
set_predicate Kernel_d / kernel_m (A R B S z U F) in M using J :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(F,A,B) ∧
    (∀ u ∈ U, u ∈ A ∧ ∃ v ∈ U, BooleanZF.imp_sat_l(A,R,u,z,v) ∧
      BooleanZF.imp_sat_l(B,S,u,z,v)) ∧
    (∀ a e, Formula.satisfies_orderedPairMem_iff(a,e,F) → (Formula.satisfies_extensionalEq_iff_eq(a,z) ↔ Formula.satisfies_extensionalEq_iff_eq(e,z))) ∧
    (∀ u ∈ U, ∀ a e m n, Formula.satisfies_orderedPairMem_iff(a,e,F) →
      Formula.satisfies_orderedPairMem_iff(m,n,F) → BooleanZF.meet_sat_d(A,R,a,u,m) →
        BooleanZF.meet_sat_d(B,S,e,u,n))⟫

set_predicate Mixed_d / mixed_m (A R B S G U a e p) in M using J :=
  ⟪p ∈ U ∧ a ∈ A ∧
    (∃ D, (∀ x, x ∈ D ↔ Moves_d(G,e,x)) ∧ BooleanZF.bsup_sat_l(B,S,D,p)) ∧
    (∀ v ∈ U, Formula.satisfies_orderedPairMem_iff(p,v,S) ↔
      Formula.satisfies_orderedPairMem_iff(a,v,R))⟫

set_predicate Supports_d / supports_m () bound in M using J :=
  ⟪∀ A R B S z G U F, BooleanZF.cba_sat_l(A,R,z) → BooleanZF.cba_sat_l(B,S,z) →
    Action_d(B,S,G,U) → Kernel_d(A,R,B,S,z,U,F) →
    ∀ a e, Formula.satisfies_orderedPairMem_iff(a,e,F) → ∃ p, Mixed_d(A,R,B,S,G,U,a,e,p)⟫
end

variable {A R B S z G U F a e : M.Domain}

theoremₛ upper_test (left : BooleanZF.Cba_d pairs A R z)
    (right : BooleanZF.Cba_d pairs B S z) (act : Action_d pairs B S G U)
    (support : Kernel_d pairs A R B S z U F) (ae : M.PairMember pairs a e F)
    {v : M.Domain} (hv : M.mem v U) :
    M.PairMember pairs e v S ↔ M.PairMember pairs a v R := by
  obtain_dep ⟨va,n,hn,negA,negB⟩ := support.2.1 v hv
  have vb := ((act.2.2.2.2 v).mp hv).1
  have ha := support.1.input_mem_of_pairMember ae
  have he := support.1.output_mem_of_pairMember ae
  obtain_dep ⟨m,am⟩ := left.meet a n ha negA.1
  obtain_dep ⟨t,_,mt⟩ := support.1.2.2 m am.1
  have et := support.2.2.2 n hn a e m t ae mt am
  exact (right.toBoolean_d.neg_test_l pairs he vb negB et).trans
    ((support.2.2.1 m t mt).symm.trans (left.toBoolean_d.neg_test_l pairs ha va negA am).symm)

/-- Taking the least upper bound of the actual orbit gives the projection
to the fixed algebra. This part is independent of the first mixture. -/
theoremₛ orbit_projection (right : BooleanZF.Cba_d pairs B S z)
    (act : Action_d pairs B S G U) (he : M.mem e B) :
    ∃ p, M.mem p U ∧
      (∃ D, (∀ x, M.mem x D ↔ Moves_d pairs G e x) ∧ BooleanZF.Bsup_d pairs B S D p) ∧
      ∀ v, M.mem v U → (M.PairMember pairs p v S ↔ M.PairMember pairs e v S) := by
  obtainₛ D,cut := ⟪x ∈ B | moves_sat_l(G,e,x)⟫ using pairs
  have sub : M.MemberSubset D B := fun x hx => ((cut x).mp hx).1
  have read (x) : M.mem x D ↔ Moves_d pairs G e x := by
    refine (cut x).trans ⟨And.right,?_⟩
    rintro ⟨g,hg,h⟩
    exact ⟨(act.1 g hg).1.1.1.output_mem_of_pairMember h,g,hg,h⟩
  obtain_dep ⟨p,sup⟩ := right.sup D sub
  have ep := sup.2.1 e ((read e).mpr (act.2.1 e he))
  refine ⟨p,(act.2.2.2.2 p).mpr ⟨sup.1,?_⟩,⟨D,read,sup⟩,?_⟩
  · intro g hg
    obtain ⟨bij,order⟩ := act.1 g hg
    obtain_dep ⟨t,ht,pt⟩ := bij.1.1.2.2 p sup.1
    obtain_dep ⟨r,hr,rp⟩ := bij.2 p sup.1
    have tp : M.PairMember pairs t p S := by
      apply (order p r t p pt rp).mp
      apply sup.2.2 r hr
      intro x hx
      obtain_dep ⟨y,_,xy⟩ := bij.1.1.2.2 x (sub x hx)
      have ey := act.2.2.2.1 e x y ((read x).mp hx) ⟨g,hg,xy⟩
      exact (order x r y p xy rp).mpr (sup.2.1 y ((read y).mpr ey))
    have pt' : M.PairMember pairs p t S := by
      apply sup.2.2 t ht
      intro y hy
      obtain_dep ⟨x,_,xy⟩ := bij.2 y (sub y hy)
      have yx := act.2.2.1 x y ⟨g,hg,xy⟩
      have ex := act.2.2.2.1 e y x ((read y).mp hy) yx
      exact (order x p y t xy pt).mp (sup.2.1 x ((read x).mpr ex))
    have eq := right.order.antisymm t p ht sup.1 tp pt'
    exact eq ▸ pt
  intro v hv
  obtain ⟨vb,fixed⟩ := (act.2.2.2.2 v).mp hv
  refine ⟨fun pv => right.order.trans e p v he sup.1 vb ep pv,?_⟩
  intro ev
  apply sup.2.2 v vb
  intro x hx
  obtain_dep ⟨g,hg,ex⟩ := (read x).mp hx
  exact ((act.1 g hg).2 e v x v ex (fixed g hg)).mp ev

theoremₛ supports : Supports_d pairs := by
  intro A R B S z G U F left right act support a e ae
  obtain_dep ⟨p,pu,orb,least⟩ := orbit_projection Z right act (support.1.output_mem_of_pairMember ae)
  exact ⟨p,pu,support.1.input_mem_of_pairMember ae,orb,fun v hv =>
    (least v hv).trans (upper_test Z left right act support ae hv)⟩

def supportsLaw : Sentence := ⟨supports_m,supports_m_freeClosed⟩

theoremₛ derives_supportsLaw : Derives ZFC supportsLaw := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (supports_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (supports z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Support
