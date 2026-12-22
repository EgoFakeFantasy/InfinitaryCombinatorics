import Formalizations.UniversalNull.RandomResidualFilter

/-! Choose a two-valued extension of each condition. A trial contains
one voter per positive cell. The choice works before the tests are known. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {Q M' E' I' J' L' U' V' W' Y' : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Through_d / through_m (A S z x Y) in M using K₀ :=
  ⟪state_sat_l(A,S,z,Y) ∧ ∀ a ∈ A, x ∈ a → a ∈ Y⟫

theoremₛ condition_panel (hw : M.IsOmega w) (reg : Regular_d M D V A S z)
    (alg : BooleanZF.Cba_d pairs A S z) :
    ∃ F, Panel_d pairs A S z D F ∧ ∀ x, M.mem x D → ∀ a, M.mem a A → M.mem x a → Vote_d M F a x := by
  obtainₛ B,pb := ⟪𝒫(A)⟫
  let ρ := (((Definable.nilEnv w).push A).push S).push z
  let φ : BinarySchema 3 := {
    code := closedₛ through_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read x Y : φ.denote ρ x Y ↔ Through_d pairs A S z x Y :=
    readₛ through_sat_l pairs Z.1 ((ρ.push x).push Y) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := D) (Y := B) (by
    intro x hx
    obtainₛ C,cut := ⟪a ∈ A | x ∈ a⟫
    have base : Base_d M A S z C := by
      have top := (reg.1 D).mpr ⟨fun y hy => ⟨hy,Insertion.proper Z hy⟩,fun _ _ _ h _ => h.1,
        fun _ h _ _ => h⟩
      refine ⟨fun a h => ((cut a).mp h).1,fun h => reg.2.1 x ((cut z).mp h).2,
        ⟨D,(cut D).mpr ⟨top,hx⟩⟩,?_⟩
      intro a ha b hb
      obtain ⟨aa,xa⟩ := (cut a).mp ha
      obtain ⟨ba,xb⟩ := (cut b).mp hb
      obtain_dep ⟨d,meet⟩ := alg.meet a b aa ba
      have xd := (ropen_meet_values_l zf reg.1 reg.2.2 alg.toBoolean_d aa ba meet x).mpr ⟨xa,xb⟩
      exact ⟨d,(cut d).mpr ⟨meet.1,xd⟩,BooleanZF.meet_bounds_d pairs alg.order meet⟩
    obtain_dep ⟨Y,b,cy,maxi⟩ := maximal Z hw base
    exact ⟨Y,(pb Y).mpr b.1,(read x Y).mpr ⟨state_of_maximal Z (finitary Z alg) b maxi,
      fun a ha xa => cy a ((cut a).mpr ⟨ha,xa⟩)⟩⟩)
  have get x Y xy := (read x Y).mp (law x Y xy)
  refine ⟨F,⟨B,pb,fn,fun x Y xy => (get x Y xy).1⟩,?_⟩
  intro x hx a ha xa
  obtain_dep ⟨Y,_,xy⟩ := fn.2.2 x hx
  exact ⟨Y,xy,(get x Y xy).2 a ha xa⟩

theoremₛ random_panel_data (hw : M.IsOmega w) (random : Full_d pairs w P D V)
    (reg : Regular_d M D V A S z) (alg : BooleanZF.Cba_d pairs A S z) :
    ∃ I L F, Trials_d pairs w D I L ∧ Panel_d pairs A S z D F ∧
      Samples.Positive_d pairs w A z L F ∧
      (∀ W, M.mem W L ↔ M.MemberSubset W I ∧ CellTail_d pairs w P D I W) ∧
      ∀ Y, M.mem Y D → ∀ a, M.mem a A → M.mem Y a → Vote_d M F a Y := by
  obtain_dep ⟨I,L,tr,cut⟩ := cell_filter Z hw random
  obtain_dep ⟨F,pan,vote⟩ := condition_panel Z hw reg alg
  refine ⟨I,L,F,tr,pan,?_,cut,vote⟩
  intro a ha ne
  obtain_dep ⟨X,xa⟩ := nonempty_open Z reg ne
  have op := (reg.1 a).mp ha
  have hx := (op.1 X xa).1
  obtain ⟨mx,nx⟩ := (random.1 X).mp hx
  have ex : ∃ i, M.mem i w ∧ ¬ Bound_d pairs w P i X := by
    apply Classical.byContradiction
    intro h
    exact nx ((null_iff_bound Z hw random.2.1.1 mx.1).mpr
      (fun i hi => Classical.byContradiction (fun b => h ⟨i,hi,b⟩)))
  obtain_dep ⟨i,hi,big⟩ := ex
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i hi
  obtainₛ J,pj := ⟪𝒫(j)⟫
  obtain_dep ⟨m,hm,jm⟩ := small_words Z hw hj pj
  obtainₛ T,sing := ⟪{X}⟫
  obtain_dep ⟨e,empty,_⟩ := hw.1.1
  have fin := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty) (a := X)
    (fun y => (sing y).trans ⟨Or.inr,fun h => h.elim (fun v => (empty y v).elim) id⟩)
  obtainₛ W,ok := ⟪Q ∈ I | enough_sat_l(F,m,a,Q)⟫ using pairs
  refine ⟨m,hm,W,(cut W).mpr ⟨fun Q h => ((ok Q).mp h).1,T,
    fun Y h => ((sing Y).mp h).symm ▸ hx,fin,j,hj,?_⟩,fun Q h => ((ok Q).mp h).2⟩
  intro Q h U err n hn dec cells
  refine (ok Q).mpr ⟨h,?_⟩
  intro H part
  have keep Y (yq : M.mem Y Q) (yx : M.MemberSubset Y X) : M.mem Y H := by
    have yd := cells.1 Y yq
    have en := (random.2.1.2.2.2.1 Y yd X hx).mpr yx
    exact (part Y).mpr ⟨yq,vote Y yd a ha (op.2.1 X Y hx ⟨yd,Insertion.proper Z yd,en⟩ xa)⟩
  obtain_dep ⟨K,jh,le⟩ := residue_rate Z hw random hn hj sj.predecessor_mem err dec cells
    ((sing X).mpr rfl) mx.1 big pj keep
  obtainₛ B,mh := ⟪m × H⟫ using pairs
  exact ⟨B,mh,trans Z le (product Z jh mh jm (CantorMass.refl Z H))⟩

theoremₛ random_panel (hw : M.IsOmega w) (random : Full_d pairs w P D V)
    (reg : Regular_d M D V A S z) (alg : BooleanZF.Cba_d pairs A S z) :
    ∃ I L F, Trials_d pairs w D I L ∧ Panel_d pairs A S z D F ∧
      Samples.Positive_d pairs w A z L F := by
  obtain_dep ⟨I,L,F,tr,pan,pos,_⟩ := random_panel_data Z hw random reg alg
  exact ⟨I,L,F,tr,pan,pos⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
