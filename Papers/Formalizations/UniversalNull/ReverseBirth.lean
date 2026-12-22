import Formalizations.UniversalNull.BirthProduct

/-! Derive the forest orbit cover from independence and the fixed-algebra
identity. Compute the two supports using the constructed evaluation. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
variable {U Y H h : M.Domain}

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate Forest_d / forest_m (A R B S Y G) in M using J :=
  ⟪(∀ q ∈ Y, ∀ x, moves_sat_l(G,q,x) → x ∈ Y) ∧
    ∀ D, D ⊆ Y → ∀ p, BooleanZF.bsup_sat_l(A,R,D,p) → BooleanZF.bsup_sat_l(B,S,D,p)⟫

set_predicate Realization_d / realization_m () bound in M using J :=
  ⟪∀ A R B S z b Y U G H, BooleanZF.cba_sat_l(A,R,z) → BooleanZF.cba_sat_l(B,S,z) →
    ¬ Formula.satisfies_extensionalEq_iff_eq(b,z) → (∀ x ∈ B, entry_sat_l(x,b,S)) →
    shared_sat_l(A,R,B,S,z,b,Y) → shared_sat_l(A,R,B,S,z,b,U) →
    product_sat_l(A,R,z,Y,U) → action_sat_l(A,R,G,U) → action_sat_l(B,S,H,U) →
    Forest_d(A,R,B,S,Y,G) →
    ∃ T C F h, agreement_sat_l(A,R,B,S,z,Y,U,T) ∧
      (∀ q, q ∈ C ↔ q ∈ Y ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(q,z)) ∧
      initial_sat_l(A,R,B,S,z,G,U,C,T) ∧ localFamily_sat_l(A,R,B,S,z,U,F) ∧
      (∀ g ∈ G, ∃ f ∈ F, translate_sat_l(A,B,g,T,f)) ∧
      (∀ f ∈ F, ∃ g ∈ G, translate_sat_l(A,B,g,T,f)) ∧
      Formula.satisfies_isFunctionFromTo_iff(h,A,B) ∧
      ∀ a e, entry_sat_l(a,e,h) → join_sat_l(B,S,F,a,e) ∧ ∃ p, mixed_sat_l(A,R,B,S,H,U,a,e,p)⟫
end

theoremₛ forest_cover (left : BooleanZF.Cba_d pairs A R z)
    (right : BooleanZF.Cba_d pairs B S z) (forest : Shared_d pairs A R B S z b Y)
    (label : Shared_d pairs A R B S z b U) (prod : Product_d pairs A R z Y U)
    (act : Action_d pairs A R G U) (stable : Forest_d pairs A R B S Y G)
    (agree : Agreement_d pairs A R B S z Y U T)
    (q : M.Domain) (hq : M.mem q Y) (nz : q ≠ z) (v : M.Domain) (hv : M.mem v B)
    (upper : ∀ x e, Moves_d pairs G q x → ent x e T → ent e v S) :
    ∀ d, M.mem d B → ent d v S := by
  have qa := forest.1 q hq
  obtain_dep ⟨p,pu,⟨L,read,sup⟩,least⟩ := orbit_projection Z left act qa
  have qp := (least p pu).mp (left.order.refl p sup.1)
  obtain_dep ⟨n,nu,na,nb⟩ := label.2.2.2.2 p pu
  have zero : n = z := by
    apply Classical.byContradiction
    intro nn
    obtain_dep ⟨m,meet⟩ := left.meet q n qa na.1
    exact prod.1 q hq n nu nz nn m meet ((left.toBoolean_d.neg_test_l pairs qa sup.1 na meet).mp qp)
  have old := stable.2 L (fun x hx => stable.1 q hq x ((read x).mp hx)) p sup
  have pv : ent p v S := by
    apply old.2.2 v hv
    intro x hx
    have move := (read x).mp hx
    exact upper x x move (agree.2.2.2.2.1 x (stable.1 q hq x move))
  intro d hd
  obtain_dep ⟨m,meet⟩ := right.meet d n hd nb.1
  have mn := (BooleanZF.meet_bounds_d pairs right.order meet).2
  have mz := right.order.antisymm m z meet.1 right.bot_mem (zero ▸ mn) (right.bot_le m meet.1)
  exact right.order.trans d p v hd old.1 hv
    ((right.toBoolean_d.neg_test_l pairs hd old.1 nb meet).mpr mz) pv

theoremₛ realization_in_model : Realization_d pairs := by
  intro A R B S z b Y U G H left right nz top forest label prod act actB stable
  obtain_dep ⟨T,ev⟩ := agree Z left right nz top forest label prod
  obtainₛ C,cut := ⟪q ∈ Y | ¬ q = z⟫
  have first : Initial_d pairs A R B S z G U C T := by
    refine ⟨ev.1,ev.2.1,ev.2.2.2.2.2,ev.2.2.1,?_,?_⟩
    · intro x hx xn
      obtain_dep ⟨q,hq,u,hu,d,meet,ne,dx⟩ := prod.2 x hx xn
      obtain ⟨dq,du⟩ := BooleanZF.meet_bounds_d pairs left.order meet
      have nonzero y (le : ent d y R) : y ≠ z := fun eq => ne
        (left.order.antisymm d z meet.1 left.bot_mem (eq ▸ le) (left.bot_le d meet.1))
      exact ⟨q,(cut q).mpr ⟨hq,nonzero q dq⟩,forest.1 q hq,u,hu,nonzero u du,
        fun m hm => (meet.unique_l pairs left.order hm) ▸ dx⟩
    intro q hq
    obtain ⟨qy,qn⟩ := (cut q).mp hq
    exact forest_cover Z left right forest label prod act stable ev q qy qn
  obtain_dep ⟨F,h,result⟩ := reverse_in_model Z A R B S z G H U C T left right act actB
    label.2.2.2.2 first
  exact ⟨T,C,F,h,ev,cut,first,result⟩

def realization : Sentence := ⟨realization_m,realization_m_freeClosed⟩

theoremₛ derives_realization : Derives ZFC realization := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (realization_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (realization_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
