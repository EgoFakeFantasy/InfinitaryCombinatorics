import Formalizations.UniversalNull.Hulls
import CantorAlgebra

/-! Borel representatives in the library's completed fair-coin algebra. -/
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

theoremₛ measurable (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (h : Borel_d pairs w P X) : Meas_d pairs w P X := by
  obtain_dep ⟨B,book⟩ := algebra Z w P
  refine (book X).mp (h.2 B ⟨fun U op => (book U).mpr (meas_open Z hw py op),?_,?_⟩)
  · intro A ha U diff
    exact (book U).mpr (meas_diff Z hw py (meas_open Z hw py (open_of_clopen (full hw P)))
      ((book A).mp ha) diff)
  intro I sub count U un
  exact (book U).mpr (meas_union Z hw py count (fun A ha => (book A).mp (sub A ha)) un)

theoremₛ measurable_inter (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (mx : Meas_d pairs w P X) (my : Meas_d pairs w P Y)
    (cut : ∀ x, M.mem x U ↔ M.mem x X ∧ M.mem x Y) : Meas_d pairs w P U := by
  obtainₛ B,diff := ⟪x ∈ X | x ∉ Y⟫
  apply meas_diff Z hw py mx (meas_diff Z hw py mx my diff)
  intro x
  rw [cut x,diff x]
  exact ⟨fun h => ⟨h.1,fun bad => bad.2 h.2⟩,
    fun h => ⟨h.1,Classical.byContradiction fun n => h.2 ⟨h.1,n⟩⟩⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate OuterPiece_d / outerPiece_m (w P X i V) in M using I₀ :=
  ⟪∃ O U, CantorMass.open_sat_l(w,P,O) ∧ CantorMass.error_sat_l(w,P,i,U) ∧
    CantorMass.thick_sat_l(U,O,X) ∧ ∀ x, x ∈ V ↔ x ∈ P ∧ x ∉ O⟫

theoremₛ representative (mx : Meas_d pairs w P X) :
    ∃ Y, Borel_d pairs w P Y ∧ M.MemberSubset X Y ∧ Almost_d pairs w P Y X := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  let η := (((Definable.nilEnv w).push w).push P).push X
  let φ : BinarySchema 3 := {
    code := closedₛ outerPiece_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i V : φ.denote η i V ↔ OuterPiece_d pairs w P X i V :=
    readₛ outerPiece_sat_l pairs Z.1 ((η.push i).push V)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := w) (Y := Q) (by
    intro i hi
    obtain_dep ⟨U,C,err,cl,ok⟩ := mx.2 i hi
    obtainₛ O,un := ⟪X ∪ U⟫
    obtainₛ V,cut := ⟪x ∈ P | x ∉ O⟫
    exact ⟨V,(pq V).mpr (fun x hx => ((cut x).mp hx).1),
      (rel i V).mpr ⟨O,U,thicken err.1 cl ok un,err,un,cut⟩⟩)
  obtainₛ L,ran := ⟪ranₛ(F)⟫
  obtainₛ B,un := ⟪⋃L⟫
  obtainₛ Y,cut := ⟪x ∈ P | x ∉ B⟫
  refine ⟨Y,⟨fun x h => ((cut x).mp h).1,?_⟩,?_,?_⟩
  · intro I sigma
    refine sigma.2.1 B (sigma.2.2 L ?_ (family_size Z fn ran) B un) Y cut
    intro V hv
    obtain_dep ⟨i,iv⟩ := (ran V).mp hv
    obtain_dep ⟨O,_,op,_,_,spec⟩ := (rel i V).mp (law i V iv)
    exact sigma.2.1 O (sigma.1 O op) V spec
  · intro x hx
    refine (cut x).mpr ⟨mx.1 x hx,?_⟩
    intro xb
    obtain_dep ⟨V,hv,xv⟩ := (un x).mp xb
    obtain_dep ⟨i,iv⟩ := (ran V).mp hv
    obtain_dep ⟨_,_,_,_,thick,spec⟩ := (rel i V).mp (law i V iv)
    exact ((spec x).mp xv).2 ((thick x).mpr (.inl hx))
  intro i hi
  obtain_dep ⟨V,_,iv⟩ := fn.2.2 i hi
  obtain_dep ⟨O,U,_,err,thick,spec⟩ := (rel i V).mp (law i V iv)
  refine ⟨U,err,?_⟩
  intro x xy nx
  obtain ⟨xp,nb⟩ := (cut x).mp xy
  have xo : M.mem x O := Classical.byContradiction fun no =>
    nb ((un x).mpr ⟨V,(ran V).mpr ⟨i,iv⟩,(spec x).mpr ⟨xp,no⟩⟩)
  exact ((thick x).mp xo).resolve_left nx

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
