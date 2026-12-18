import RandomMenu

/-! Measurable exceptional sets for games of pruning infinitely branching trees. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomGame
open CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable (M : Structure.{u}) in
/-- A charge placed at a position can be kept on all its children
by making a single request. For monotone charges any request works. -/
set_predicate Marked_d / marked_m (w G S) in M :=
  ⟪∀ p X, entry_sat_l(p,X,S) → ∃ C, entry_sat_l(p,C,G) ∧
    ∀ f ∈ C, ∀ i ∈ w, ∀ q, entry_sat_l(i,q,f) → entry_sat_l(q,X,S)⟫

theoremₛ marked (hw : M.IsOmega w) (py : pow P w) (alg : Algebra_d pairs w P B)
    (board : Board_d M w D G) (rect : prod W D B) (sub : M.MemberSubset S W)
    (mark : Marked_d M w G S) : Post_d pairs w P D B G S := by
  intro p X px
  obtain ⟨hp,hx⟩ := project Z rect sub px
  obtain_dep ⟨C,pc,keep⟩ := mark p X px
  refine ⟨C,pc,?_⟩
  intro b u f hf A ha
  have r := ((board p hp).2.1 C pc).2 f hf
  obtain_dep ⟨J,edge,I,count,range⟩ := child Z hw u.1 r
  obtain_dep ⟨Y,y⟩ := liminf Z w P J
  have ry : Risk_d M w P b f Y := ⟨J,edge,y⟩
  have eq := Z.1.eq_of_same_members A Y fun x => (occurrence ha x).trans (occurrence ry x).symm
  subst A
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  apply liminf_lower Z hw py count range y ((alg X).mp hx).1 ho
  intro i T hi _ it
  obtain_dep ⟨_,q,iq,qt⟩ := (edge i T).mp it
  exact u.2 q X T (keep f hf i hi q iq) qt

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Solution_d / solution_m (w P k D B G S b) in M using J :=
  ⟪upper_sat_l(w,P,D,B,S,b) ∧ (∀ p Y, entry_sat_l(p,Y,b) → bound_sat_l(w,P,k,Y)) ∧
    ∀ p C Y, entry_sat_l(p,C,G) → entry_sat_l(p,Y,b) → ∃ L N, menu_sat_l(w,P,b,C,Y,L,N)⟫

set_predicate Games_d / games_m () bound in M using J :=
  ⟪∀ w P k D B G W S, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isPowerSet_iff(P,w) → k ∈ w → algebra_sat_l(w,P,B) →
    board_sat_l(w,D,G) → Formula.satisfies_isCartesianProduct_iff(W,D,B) →
    S ⊆ W → cap_sat_l(w,P,k,D,S) → marked_sat_l(w,G,S) → ∃ b, Solution_d(w,P,k,D,B,G,S,b)⟫

end

theoremₛ solve (hw : M.IsOmega w) (py : pow P w) (alg : Algebra_d pairs w P B)
    (board : Board_d M w D G) (rect : prod W D B) (sub : M.MemberSubset S W)
    (cap : Cap_d pairs w P k D S) (mark : Marked_d M w G S) :
    ∃ b, Solution_d pairs w P k D B G S b := by
  obtain_dep ⟨b,u,bd,sat⟩ := saturation Z hw py alg board rect (k := k) (S := S)
    ⟨fun _ h => h,sub,cap,marked Z hw py alg board rect sub mark⟩
  refine ⟨b,u,bd,?_⟩
  intro p C Y pc pY
  have hp := u.1.input_mem_of_pairMember pY
  exact menu Z hw py alg u.1 (((board p hp).2.1 C pc).2) (fun X => sat p C X Y pc pY)

noncomputable def games : Sentence := ⟨games_m,games_m_freeClosed⟩

theoremₛ realizes_games : Games_d pairs := by
  intro w P k D B G W S hw py _ alg board rect sub cap mark
  exact solve Z hw py alg board rect sub cap mark

theoremₛ derives_games : Derives ZFC games := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (games_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (realizes_games z)

end RandomGame
end InfinitaryCombinatorics.CountableSupport
