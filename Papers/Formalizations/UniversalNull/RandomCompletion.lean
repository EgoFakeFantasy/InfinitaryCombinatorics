import Formalizations.UniversalNull.RandomOrder

/-! Identify the regular-open completion with completed fair-coin
events modulo null. Use the library supremum, without choosing any
external countable sequence of representatives. -/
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
variable {A B E F G H I J K L S U W Y z : M.Domain}

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Represents_d / represents_m (w P D X U) in M using I₀ :=
  ⟪∀ Y, Y ∈ U ↔ Y ∈ D ∧ CantorMass.almost_sat_l(w,P,Y,X)⟫
end

variable (hw : M.IsOmega w) (random : Full_d pairs w P D V)
include hw random

theoremₛ represents_open (mx : Meas_d pairs w P X) (rep : Represents_d pairs w P D X U) :
    Ropen_d D V D U := by
  have pos := random.2.1
  have py := pos.1
  have inc := pos.2.2.2.1
  have nz Y (hy : M.mem Y D) : Y ≠ D := fun e => KP.mem_irrefl_d kp D (e ▸ hy)
  refine ⟨fun Y h => ⟨((rep Y).mp h).1,nz Y ((rep Y).mp h).1⟩,?_,?_⟩
  · intro Y W hy wy yu
    exact (rep W).mpr ⟨wy.1,almost_trans Z hw py
      (almost_incl Z hw P ((inc W wy.1 Y hy).mp wy.2.2)) ((rep Y).mp yu).2⟩
  intro Y hy _ dense
  obtain ⟨my,_⟩ := pos.2.2.1 Y hy
  obtainₛ B,diff := ⟪x ∈ Y | x ∉ X⟫
  refine (rep Y).mpr ⟨hy,(almost_null Z my.1 diff).mpr ?_⟩
  apply Classical.byContradiction
  intro ne
  have hb := (random.1 B).mpr ⟨meas_diff Z hw py my mx diff,ne⟩
  have by' := (inc B hb Y hy).mpr (fun x h => ((diff x).mp h).1)
  obtain_dep ⟨W,wb,wu⟩ := dense B ⟨hb,nz B hb,by'⟩
  have sub := (inc W wb.1 B hb).mp wb.2.2
  obtain ⟨mw,nw⟩ := pos.2.2.1 W wb.1
  exact nw ((almost_null Z mw.1 (Y := X) (A := W) (fun x =>
    ⟨fun h => ⟨h,((diff x).mp (sub x h)).2⟩,And.left⟩)).mp ((rep W).mp wu).2)

theoremₛ open_represents (op : Ropen_d D V D U) :
    ∃ X, Sup_d pairs w P U X ∧ Represents_d pairs w P D X U := by
  have pos := random.2.1
  have py := pos.1
  have inc := pos.2.2.2.1
  have meas X (hx : M.mem X U) := (pos.2.2.1 X (op.1 X hx).1).1
  obtain_dep ⟨X,sup⟩ := supremum Z hw py meas
  refine ⟨X,sup,fun Y => ⟨fun hy => ⟨(op.1 Y hy).1,sup.2.1 Y hy⟩,?_⟩⟩
  rintro ⟨hy,yx⟩
  apply op.2.2 Y hy (fun e => KP.mem_irrefl_d kp D (e ▸ hy))
  intro W wy
  obtain ⟨mw,nw⟩ := pos.2.2.1 W wy.1
  have wx := almost_trans Z hw py (almost_incl Z hw P ((inc W wy.1 Y hy).mp wy.2.2)) yx
  apply Classical.byContradiction
  intro none
  obtainₛ B,bc := ⟪x ∈ P | x ∉ W⟫
  have xb : Almost_d pairs w P X B := by
    apply sup_le Z hw py (fun Z' hz => (meas Z' hz).1) sup
    intro T ht
    obtainₛ A,cut := ⟪x ∈ T | x ∈ W⟫
    have mt := meas T ht
    have diff x : M.mem x A ↔ M.mem x T ∧ ¬ M.mem x B := by
      refine (cut x).trans (and_congr_right fun xt => ?_)
      exact ⟨fun h xb => ((bc x).mp xb).2 h,fun h =>
        Classical.byContradiction fun n => h ((bc x).mpr ⟨mt.1 x xt,n⟩)⟩
    apply (almost_null Z mt.1 diff).mpr
    apply Classical.byContradiction
    intro big
    have ha := (random.1 A).mpr ⟨measurable_inter Z hw py mt mw cut,big⟩
    have ne : A ≠ D := fun e => KP.mem_irrefl_d kp D (e ▸ ha)
    have td := (op.1 T ht).1
    have at' := (inc A ha T td).mpr fun x h => ((cut x).mp h).1
    have aw := (inc A ha W wy.1).mpr fun x h => ((cut x).mp h).2
    exact none ⟨A,⟨ha,ne,aw⟩,op.2.1 T A td ⟨ha,ne,at'⟩ ht⟩
  exact nw ((almost_null Z mw.1 (Y := B) (A := W) (fun x =>
    ⟨fun h => ⟨h,fun e => ((bc x).mp e).2 h⟩,And.left⟩)).mp (almost_trans Z hw py wx xb))

theoremₛ represents_order (mx : Meas_d pairs w P X)
    (xu : Represents_d pairs w P D X U) (yw : Represents_d pairs w P D Y W) :
    M.MemberSubset U W ↔ Almost_d pairs w P X Y := by
  constructor
  · intro sub
    by_cases n : Null_d pairs w P X
    · intro i hi
      obtain_dep ⟨O,op,light,le⟩ := n.2 i hi
      exact ⟨O,⟨op,light⟩,fun x hx _ => le x hx⟩
    have xd := (random.1 X).mpr ⟨mx,n⟩
    exact ((yw X).mp (sub X ((xu X).mpr ⟨xd,almost_incl Z hw P (fun _ h => h)⟩))).2
  intro xy T ht
  obtain ⟨td,tx⟩ := (xu T).mp ht
  exact (yw T).mpr ⟨td,almost_trans Z hw random.2.1.1 tx xy⟩

theoremₛ borel_represents (op : Ropen_d D V D U) :
    ∃ Y, Borel_d pairs w P Y ∧ Represents_d pairs w P D Y U := by
  obtain_dep ⟨X,sup,rep⟩ := open_represents Z hw random op
  obtain_dep ⟨Y,borel,sub,yx⟩ := representative Z sup.1
  have xy := almost_incl Z hw P sub
  exact ⟨Y,borel,fun W => (rep W).trans
    (and_congr_right fun _ => ⟨fun wx => almost_trans Z hw random.2.1.1 wx xy,
      fun wy => almost_trans Z hw random.2.1.1 wy yx⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
