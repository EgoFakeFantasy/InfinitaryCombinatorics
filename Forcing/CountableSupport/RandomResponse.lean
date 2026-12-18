import RandomMoves

/-! An internal pruning game with a random parameter and countably many starting positions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomGame
open CantorMass RowQuotient YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Charges_d / charges_m (w P D G W R) in M using J :=
  ⟪∀ k ∈ w, (∃ S, entry_sat_l(k,S,R)) ∧
    ∀ S, entry_sat_l(k,S,R) → S ⊆ W ∧ cap_sat_l(w,P,k,D,S) ∧ marked_sat_l(w,G,S)⟫

set_predicate Plays_d / plays_m (w P D G R N) in M using J :=
  ⟪∀ x, random_sat_l(w,P,N,x) → ∀ T ∈ N, Formula.satisfies_isFunctionFromTo_iff(T,w,D) →
    ∃ k ∈ w, ∃ p b S, entry_sat_l(k,p,T) ∧ p ∈ N ∧ entry_sat_l(k,S,R) ∧
      outside_sat_l(b,x,p) ∧ moves_sat_l(w,D,G,S,b,N,x)⟫

set_predicate Response_d / response_m () bound in M using J :=
  ⟪∀ w P D B G W R, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    algebra_sat_l(w,P,B) → board_sat_l(w,D,G) →
    (∀ u ∈ G, ∃ p C, p ∈ D ∧ kpair_sat_l(u,p,C)) →
    Formula.satisfies_isCartesianProduct_iff(W,D,B) → Charges_d(w,P,D,G,W,R) →
    ∃ F, ∀ χ I N, hsub_sat_l(w,χ,I,N) → w ∈ N → F ∈ N → Plays_d(w,P,D,G,R,N)⟫

end

/-- Start the game at a suitable index of any proposed sequence.
The same hull parameter works for all sequences and all random points.
All choices of subsequent requests may depend on the point. -/
theoremₛ response_on_hulls (hw : M.IsOmega w) (py : pow P w) (alg : Algebra_d pairs w P B)
    (board : Board_d M w D G) (pos : ∀ u, M.mem u G → ∃ p C, M.mem p D ∧ KPair_d M u p C)
    (rect : prod W D B) (charged : Charges_d pairs w P D G W R) :
    OnHulls pairs w (Plays_d pairs w P D G R) := by
  obtain_dep ⟨F,st⟩ := stack Z hw py alg board rect (R := R) (by
    intro k hk
    obtain_dep ⟨S,ks⟩ := (charged k hk).1
    exact ⟨S,ks,(charged k hk).2 S ks⟩)
  have valid k S p X hk ks px :=
    ((alg X).mp (project Z rect ((charged k hk).2 S ks).1 (p := p) px).2).1
  obtain_dep ⟨t,play⟩ := OnHulls.both Z (start Z hw py st) (moves Z alg board st pos valid)
  refine ⟨t,?_⟩
  intro χ I N hull wn tn x rand T nt fn
  obtain ⟨init,step⟩ := play χ I N hull wn tn
  obtain_dep ⟨k,p,b,hk,kp',kb,out⟩ := init x rand T nt fn
  obtain_dep ⟨g,kg,S,ks,sol⟩ := st.2 k hk
  have eq := st.1.2 k b g kb kg
  subst g
  exact ⟨k,hk,p,b,S,kp',hull_lookup Z hull fn.1 nt (hull_nat Z hull wn k hk) kp',
    ks,out,step x rand k b S hk kb sol ks⟩

noncomputable def response : Sentence := ⟨response_m,response_m_freeClosed⟩

theoremₛ realizes_response : Response_d pairs := by
  intro w P D B G W R hw py alg board pos rect charged
  exact response_on_hulls Z hw py alg board pos rect charged

theoremₛ derives_response : Derives ZFC response := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (response_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (realizes_response z)

end RandomGame
end InfinitaryCombinatorics.CountableSupport
