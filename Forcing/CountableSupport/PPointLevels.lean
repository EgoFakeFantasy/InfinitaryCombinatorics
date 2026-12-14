import PPointDiagonal

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace PPoint

variable {ω D F : M.Domain}

variable (M : Structure.{u}) in
set_predicate Common_d / common_m (D L) in M :=
  ⟪L ⊆ D → ∃ Y ∈ D, ∀ X ∈ L, Y ⊆ X⟫

theorem finite_refinement (hw : M.IsOmega ω) (base : PBase_d pairs ω D)
    {L} (small : Finite_d pairs ω L) (sub : M.MemberSubset L D) :
    ∃ Y, M.mem Y D ∧ ∀ X, M.mem X L → M.MemberSubset Y X := by
  let η := (Definable.nilEnv D).push D
  let φ : UnarySchema 1 := { code := closedₛ common_m (.bound 1) .newest }
  have law A : φ.denote η A ↔ Common_d M D A :=
    readₛ common_sat_l M (η.push A) (.bound 1) .newest
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  apply (law L).mp _ sub
  apply ZF.finite_ind_l pairs zf hw φ η _ _ L small
  · intro E empty
    obtain_dep ⟨Y, yd, _⟩ := base.2.1 ω (fun _ h => h)
    exact (law E).mpr (fun _ => ⟨Y, yd, fun x h => (empty x h).elim⟩)
  intro X a Y _ ih add
  apply (law Y).mpr
  intro yd
  obtain_dep ⟨U, ud, below⟩ := (law X).mp ih (fun x h => yd x ((add x).mpr (Or.inl h)))
  obtain_dep ⟨B, bd, bu, ba, _⟩ := base.2.2.1 U ud a (yd a ((add a).mpr (.inr rfl))) o ho
  refine ⟨B, bd, fun W h => ?_⟩
  rcases (add W).mp h with wx | rfl
  · exact fun z hz => below W wx z (bu z hz)
  exact ba

variable (M : Structure.{u}) in
set_predicate Refines_d / refines_m (D F n Y) in M :=
  ⟪∀ X ∈ D, entry_sat_l(n, X, F) → Y ⊆ X⟫

/-- A level can contain several possible answers to a finite decision.
There need only be a common refinement at each individual level. -/
def Levels (M : Structure.{u}) (ω D F : M.Domain) : Prop :=
  ∀ n, M.mem n ω → ∃ Y, M.mem Y D ∧ Refines_d M D F n Y

theorem sequence_levels (seq : M.IsSetFunctionFromTo pairs F ω D) : Levels M ω D F := by
  intro n hn
  obtain_dep ⟨Y, yd, ny⟩ := seq.2.2 n hn
  exact ⟨Y, yd, fun X _ nx z hz => seq.1.2 n Y X ny nx ▸ hz⟩

theorem finite_levels (hw : M.IsOmega ω) (base : PBase_d pairs ω D)
    (finite : ∀ n, M.mem n ω → ∃ L, Finite_d pairs ω L ∧ M.MemberSubset L D ∧
      ∀ X, M.mem X D → Entry_d M n X F → M.mem X L) : Levels M ω D F := by
  intro n hn
  obtain_dep ⟨L, small, sub, all⟩ := finite n hn
  obtain_dep ⟨Y, yd, below⟩ := finite_refinement Z hw base small sub
  exact ⟨Y, yd, fun X xd nx => below X (all X xd nx)⟩

/-- Uniformize inside the full model before reflecting a single
witness. No sequence of selected refinements is required in the hull. -/
theorem level_diagonal (hw : M.IsOmega ω) (base : PBase_d pairs ω D)
    (levels : Levels M ω D F) : ∃ Y, Diagonal_d M ω D F Y := by
  let η := ((Definable.nilEnv F).push D).push F
  let φ : BinarySchema 2 := {
    code := closedₛ refines_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i Y : φ.denote η i Y ↔ Refines_d M D F i Y :=
    readₛ refines_sat_l M Z.1 ((η.push i).push Y) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := ω) (Y := D) (by
    intro i hi
    obtain_dep ⟨Y, yd, fit⟩ := levels i hi
    exact ⟨Y, yd, (law i Y).mpr fit⟩)
  obtain_dep ⟨B, bd, good⟩ := diagonal Z hw base fn
  refine ⟨B, bd, fun i hi => ?_⟩
  obtain_dep ⟨n, hn, above, below⟩ := good i hi
  obtain_dep ⟨Y, yd, ny⟩ := fn.2.2 n hn
  exact ⟨n, hn, above, fun X xd nx z zb zn =>
    (law n Y).mp (pick n Y ny) X xd nx z (below Y yd ny z zb zn)⟩

end PPoint

end InfinitaryCombinatorics.CountableSupport
