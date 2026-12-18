import RandomSaturation

/-! Countable menus of replies for reals random over a hull. -/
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

section
variable (M : Structure.{u})

set_predicate Safe_d / safe_m (w P b X f) in M :=
  ⟪∃ A, risk_sat_l(w,P,b,f,A) ∧ ∀ x, x ∈ X ↔ x ∈ P ∧ x ∉ A⟫

set_predicate Escapes_d / escapes_m (w b f x) in M :=
  ⟪∀ n ∈ w, ∃ i ∈ w, n ∈ i ∧ ∃ q Y, entry_sat_l(i,q,f) ∧ entry_sat_l(q,Y,b) ∧ x ∉ Y⟫

end

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Menu_d / menu_m (w P b C Y L N) in M using J :=
  ⟪L ⊆ C ∧ Formula.satisfies_cardinalLessOrEqual_iff(L,w) ∧ null_sat_l(w,P,N) ∧
    ∀ x ∈ P, x ∉ Y → x ∉ N → ∃ f ∈ L, escapes_sat_l(w,b,f,x)⟫

theorem escape (safe : Safe_d M w P b X f) (hx : M.mem x X) : Escapes_d M w b f x := by
  obtain_dep ⟨A,r,diff⟩ := safe
  obtain ⟨xp,no⟩ := (diff x).mp hx
  intro n hn
  apply Classical.byContradiction
  intro bad
  apply no
  refine (occurrence r x).mpr ⟨xp,n,hn,?_⟩
  intro i hi ni q Y iq qy
  exact Classical.byContradiction fun h => bad ⟨i,hi,ni,q,Y,iq,qy,h⟩

/-- The Boolean union of all escape sets has a countable subunion
representative. Its complement is blocked and therefore almost
contained in the label at the current position. -/
theoremₛ menu (hw : M.IsOmega w) (py : pow P w) (alg : Algebra_d pairs w P B)
    (fn : M.IsSetFunctionFromTo pairs b D B) (good : ∀ f, M.mem f C → Reply_d M w D f)
    (blocked : ∀ X, Meas_d pairs w P X → Blocked_d pairs w P b X C → Almost_d pairs w P X Y) :
    ∃ L N, Menu_d pairs w P b C Y L N := by
  have all := meas_open Z hw py (open_of_clopen (full hw P))
  obtainₛ I,cut := ⟪X ∈ B | ∃ f ∈ C, safe_sat_l(w,P,b,X,f)⟫
  obtain_dep ⟨T,sup⟩ := supremum Z hw py (I := I) fun X hx => (alg X).mp ((cut X).mp hx).1
  obtainₛ V,v := ⟪x ∈ P | x ∉ T⟫
  obtainₛ N,diff := ⟪x ∈ V | x ∉ Y⟫
  have small : Null_d pairs w P N := by
    have m := meas_diff Z hw py all sup.1 v
    apply (almost_null Z m.1 diff).mp
    apply blocked V m
    intro f hf A ra
    obtain_dep ⟨A',ra',ma',_⟩ := risk Z hw py alg fn (good f hf)
    have eq := Z.1.eq_of_same_members A A' fun x => (occurrence ra x).trans (occurrence ra' x).symm
    subst A'
    obtainₛ X,d := ⟪x ∈ P | x ∉ A⟫
    have hx := (cut X).mpr ⟨(alg X).mpr (meas_diff Z hw py all ma' d),f,hf,A,ra,d⟩
    intro i hi
    obtain_dep ⟨U,e,cover⟩ := sup.2.1 X hx i hi
    refine ⟨U,e,?_⟩
    intro x h no
    obtain ⟨xp,out⟩ := (v x).mp h
    exact cover x ((d x).mpr ⟨xp,no⟩) out
  obtain_dep ⟨K,count,ki,un⟩ := sup.2.2
  let ρ := (((Definable.nilEnv w).push w).push P).push b
  let φ : BinarySchema 3 := {
    code := closedₛ safe_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X f : φ.denote ρ X f ↔ Safe_d M w P b X f :=
    readₛ safe_sat_l M Z.1 ((ρ.push X).push f)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,gn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := K) (Y := C) (by
    intro X hx
    obtain_dep ⟨_,f,hf,ok⟩ := (cut X).mp (ki X hx)
    exact ⟨f,hf,(rel X f).mpr ok⟩)
  obtainₛ L,ran := ⟪ranₛ(g)⟫
  refine ⟨L,N,?_,small_range Z (hw.isOrdinal kp) count gn.1 gn.2.1 ran,small,?_⟩
  · intro f hf
    obtain_dep ⟨X,xf⟩ := (ran f).mp hf
    exact gn.output_mem_of_pairMember xf
  intro x xp no out
  have xt : M.mem x T := Classical.byContradiction fun h => out ((diff x).mpr
    ⟨(v x).mpr ⟨xp,h⟩,no⟩)
  obtain_dep ⟨X,hx,mem⟩ := (un x).mp xt
  obtain_dep ⟨f,_,xf⟩ := gn.2.2 X hx
  exact ⟨f,(ran f).mpr ⟨X,xf⟩,escape ((rel X f).mp (pick X f xf)) mem⟩

end RandomGame
end InfinitaryCombinatorics.CountableSupport
