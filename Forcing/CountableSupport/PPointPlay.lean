import PPointStrategy

/-! The P-point selects a single infinite play from an internal response schedule. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace PPoint
open RowQuotient
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W K V R G U : M.Domain}

variable (M : Structure.{u}) in
set_predicate Live_d / live_m (w G F H Y q) in M :=
  ⟪∃ n ∈ w, ∃ E, entry_sat_l(n,E,F) ∧ q ∈ E ∧
    (∀ x ∈ Y, x ∈ n → entry_sat_l(x,q,H)) ∧
    ∀ X, entry_sat_l(q,X,G) → ∀ x ∈ Y, x ∉ n → x ∈ X⟫

variable (M : Structure.{u}) in
set_predicate Jump_d / jump_m (V H Y i p q) in M :=
  ⟪entry_sat_l(q,p,V) ∧ (i ∈ Y → entry_sat_l(i,q,H))⟫

/-- A P-point selection principle for fusion. Every state admits
arbitrarily long requests on one base member. Positive answers
survive a transition. There is a play answering an entire base
member, with the ith answer available by the next move. -/
theoremₛ play (hw : M.IsOmega w) (base : PBase_d pairs w D)
    (all : ∀ p, M.mem p Q → ∃ X, M.mem X D ∧ Possible_d M w Q V H p X)
    (down : ∀ p q, M.mem p Q → M.mem q Q → Entry_d M q p V →
      ∀ x, Entry_d M x p H → Entry_d M x q H)
    (hp : M.mem p Q) :
    ∃ Y U, M.mem Y D ∧ M.IsSetFunctionFromTo pairs U w Q ∧
      (∀ o, (∀ x, ¬ M.mem x o) → Entry_d M o p U) ∧
      ∀ i j q r, M.SuccessorOf j i → Entry_d M i q U → Entry_d M j r U →
        Jump_d M V H Y i q r := by
  obtain_dep ⟨G,fn,law⟩ := targets Z all
  obtain_dep ⟨F,plan⟩ := schedule Z hw fn law hp
  obtain_dep ⟨X,xd,diag⟩ := batch_diagonal Z hw base fn plan
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨n,hn,_,tail⟩ := diag o ho
  obtain_dep ⟨E,ne⟩ := plan.row n hn
  obtain_dep ⟨Y,yd,yx,_,yn⟩ := base.2.2.1 X xd X xd n hn
  obtainₛ C,cut := ⟪q ∈ Q | live_sat_l(w,G,F,H,Y,q)⟫
  have pe := plan.start n E ne
  have start : M.mem p C := by
    refine (cut p).mpr ⟨hp,n,hn,E,ne,pe,?_,?_⟩
    · intro x xy xn
      exact (KP.mem_irrefl_d kp n (((hw.isOrdinal kp).mem hn).transitive x xn n (yn x xy))).elim
    exact fun B pb x xy late => tail E p B ne pe pb x (yx x xy) late
  let ρ := (((Definable.nilEnv w).push V).push H).push Y
  let φ : UnarySchema (3+2) := {
    code := closedₛ jump_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i q r : φ.denote ((ρ.push i).push q) r ↔ Jump_d M V H Y i q r :=
    readₛ jump_sat_l M Z.1 (((ρ.push i).push q).push r)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨U,u,init,step⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw start (by
    intro i q hi hq
    obtain_dep ⟨qa,k,hk,A,ka,qa',old,future⟩ := (cut q).mp hq
    obtain_dep ⟨a,ha,ia,ka'⟩ := above_two Z hw hi hk
    obtain_dep ⟨m,hm,am,safe⟩ := diag a ha
    obtain_dep ⟨J,mj⟩ := plan.row m hm
    have tr := ((hw.isOrdinal kp).mem hm).transitive a am
    obtain_dep ⟨B,_,qb⟩ := fn.2.2 q qa
    obtain_dep ⟨r,rj,rq,hit⟩ := (plan.expand k m A J (tr k ka') ka mj).2 q qa' B qb
    have ra := (plan.finite m J mj).1 r rj
    have now x (xy : M.mem x Y) (xm : M.mem x m) : Entry_d M x r H := by
      by_cases xk : M.mem x k
      · exact down q r qa ra rq x (old x xy xk)
      exact hit x xm (future B qb x xy xk)
    exact ⟨r,(cut r).mpr ⟨ra,m,hm,J,mj,rj,now,
      fun B rb x xy late => safe J r B mj rj rb x (yx x xy) late⟩,
      (rel i q r).mpr ⟨rq,fun h => now i h (tr i ia)⟩⟩)
  refine ⟨Y,U,yd,⟨u.1,u.2.1,?_⟩,init,fun i j q r ij iq jr =>
    (rel i q r).mp (step i j q r ij iq jr)⟩
  intro i hi
  obtain_dep ⟨q,qc,iq⟩ := u.2.2 i hi
  exact ⟨q,((cut q).mp qc).1,iq⟩

end PPoint
end InfinitaryCombinatorics.CountableSupport
