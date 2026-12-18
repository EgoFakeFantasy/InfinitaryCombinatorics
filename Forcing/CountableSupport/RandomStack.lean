import RandomHull

/-! Uniformize the replies before taking a hull, simultaneously at every precision. -/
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

set_predicate Layer_d / layer_m (w P D B G R k b) in M using J :=
  ⟪∃ S, entry_sat_l(k,S,R) ∧ solution_sat_l(w,P,k,D,B,G,S,b)⟫

set_predicate Answer_d / answer_m (w P F t h) in M using J :=
  ⟪∃ k u p C b Y L V, kpair_sat_l(t,k,u) ∧ kpair_sat_l(u,p,C) ∧
    entry_sat_l(k,b,F) ∧ entry_sat_l(p,Y,b) ∧ kpair_sat_l(h,L,V) ∧
      menu_sat_l(w,P,b,C,Y,L,V)⟫

end

/-- The profile at index k uses cap 2⁻ᵏ. A start at that index may
have a completely different position from every other start. -/
def Stack (J : kpair_convention_l.Interpretation M) (w P D B G R F : M.Domain) : Prop :=
  Selects J w F (Layer_d J w P D B G R)

theoremₛ stack (hw : M.IsOmega w) (py : pow P w) (alg : Algebra_d pairs w P B)
    (board : Board_d M w D G) (rect : prod W D B)
    (charged : ∀ k, M.mem k w → ∃ S, ent k S R ∧ M.MemberSubset S W ∧
      Cap_d pairs w P k D S ∧ Marked_d M w G S) : ∃ F, Stack pairs w P D B G R F := by
  let ρ := ((((((Definable.nilEnv w).push w).push P).push D).push B).push G).push R
  let φ : BinarySchema 6 := {
    code := closedₛ layer_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel k b : φ.denote ρ k b ↔ Layer_d pairs w P D B G R k b :=
    readₛ layer_sat_l pairs Z.1 ((ρ.push k).push b)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply select_class Z φ ρ _ rel
  intro k hk
  obtain_dep ⟨S,ks,sub,cap,mark⟩ := charged k hk
  obtain_dep ⟨b,h⟩ := solve Z hw py alg board rect sub cap mark
  exact ⟨b,S,ks,h⟩

theoremₛ answers (st : Stack pairs w P D B G R F)
    (pos : ∀ u, M.mem u G → ∃ p C, M.mem p D ∧ KPair_d M u p C)
    (rect : prod W w G) : ∃ J, Selects pairs W J (Answer_d pairs w P F) := by
  let ρ := (((Definable.nilEnv w).push w).push P).push F
  let φ : BinarySchema 3 := {
    code := closedₛ answer_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel t h : φ.denote ρ t h ↔ Answer_d pairs w P F t h :=
    readₛ answer_sat_l pairs Z.1 ((ρ.push t).push h)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply select_class Z φ ρ _ rel
  intro t ht
  obtain_dep ⟨k,hk,u,hu,tag⟩ := (rect t).mp ht
  obtain_dep ⟨p,C,hp,code⟩ := pos u hu
  obtain_dep ⟨b,kb,S,_,sol⟩ := st.2 k hk
  obtain_dep ⟨Y,_,pY⟩ := sol.1.1.2.2 p hp
  obtain_dep ⟨L,V,good⟩ := sol.2.2 p C Y ⟨u,code,hu⟩ pY
  obtain_dep ⟨h,pair⟩ := pairs.total L V
  exact ⟨h,k,u,p,C,b,Y,L,V,tag,code,kb,pY,pair,good⟩

variable (M : Structure.{u}) in
set_predicate AllLabels_d / allLabels_m (w P F T V) in M :=
  ⟪∀ x, x ∈ V ↔ x ∈ P ∧ ∀ k ∈ w, ∀ p b Y,
    entry_sat_l(k,p,T) → entry_sat_l(k,b,F) → entry_sat_l(p,Y,b) → x ∈ Y⟫

variable (M : Structure.{u}) in
set_predicate Outside_d / outside_m (b x p) in M :=
  ⟪∃ Y, entry_sat_l(p,Y,b) ∧ x ∉ Y⟫

/-- The intersection of the exceptional sets for a sequence of
starts is null, with no independence or monotonicity hypothesis. -/
theoremₛ start (hw : M.IsOmega w) (py : pow P w) (st : Stack pairs w P D B G R F) :
    OnHulls pairs w (fun N => ∀ x, Random_d pairs w P N x →
      ∀ T, M.mem T N → M.IsSetFunctionFromTo pairs T w D →
        ∃ k p b, M.mem k w ∧ ent k p T ∧ ent k b F ∧ Outside_d M b x p) := by
  obtainₛ E,space := ⟪w ⟶ D⟫ using pairs
  let ρ := (((Definable.nilEnv w).push w).push P).push F
  let φ : BinarySchema 3 := {
    code := closedₛ allLabels_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel T V : φ.denote ρ T V ↔ AllLabels_d M w P F T V :=
    readₛ allLabels_sat_l M Z.1 ((ρ.push T).push V)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,sel⟩ := select_class Z φ ρ _ rel E (by
    intro T _
    obtainₛ V,cut := ⟪x ∈ P | ∀ k ∈ w, ∀ p b Y, entry_sat_l(k,p,T) →
      entry_sat_l(k,b,F) → entry_sat_l(p,Y,b) → x ∈ Y⟫
    exact ⟨V,cut⟩)
  refine ⟨J,?_⟩
  intro χ I N hull _ jn x rand T tn fn
  obtain_dep ⟨V,vn,cut⟩ := sel.lookup Z hull jn tn ((space T).mpr fn)
  have small : Null_d pairs w P V := by
    apply (null_iff_bound Z hw py (fun y h => ((cut y).mp h).1)).mpr
    intro k hk
    obtain_dep ⟨p,hp,kp'⟩ := fn.2.2 k hk
    obtain_dep ⟨b,kb,S,_,sol⟩ := st.2 k hk
    obtain_dep ⟨Y,_,pY⟩ := sol.1.1.2.2 p hp
    exact bound_down Z hw py (almost_incl Z hw P (fun y h =>
      ((cut y).mp h).2 k hk p b Y kp' kb pY)) (sol.2.1 p Y pY)
  apply Classical.byContradiction
  intro no
  apply rand.2 V vn small
  refine (cut x).mpr ⟨rand.1,?_⟩
  intro k hk p b Y kp' kb pY
  exact Classical.byContradiction fun out => no ⟨k,p,b,hk,kp',kb,Y,pY,out⟩

end RandomGame
end InfinitaryCombinatorics.CountableSupport
