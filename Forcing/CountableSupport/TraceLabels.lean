import TraceState

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α B R b A T t L C S D V N W E f H m : M.Domain}

variable (M : Structure.{u}) in
set_predicate LabelEdge_d / labelEdge_m (α t Y s a) in M :=
  ⟪∃ r ∈ Y, row_append_sat_l(α, t, a, s, r)⟫

variable (M : Structure.{u}) in
set_predicate Labels_d / labels_m (α t B L E i h) in M :=
  ⟪name_sat_l(B, h) ∧ ∃ Y, entry_sat_l(i, Y, E) ∧
    ∀ s a, entry_sat_l(s, a, h) ↔ s ∈ L ∧ a ∈ B ∧ labelEdge_sat_l(α, t, Y, s, a)⟫

/-- A single name for all task sets. A last-coordinate name is
activated exactly by the prefix of its row in the original task. -/
theorem trace_labels (row : Row_stage_d M α B R b)
    (two : Two_step_d M B R B b A T L C S) (seq : M.IsSetFunctionFromTo pairs E ω W)
    (t : M.Domain) :
    ∃ X f H, M.IsSetFunctionFromTo pairs f ω X ∧
      (∀ i h, Entry_d M i h f → Labels_d M α t B L E i h) ∧ Nseq_d M B b f H := by
  let η := (((((Definable.nilEnv B).push α).push t).push B).push L).push E
  let φ : BinarySchema 5 := { code := closedₛ labels_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i h : φ.denote η i h ↔ Labels_d M α t B L E i h :=
    readₛ labels_sat_l M Z.1 ((η.push i).push h) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨X, cover⟩ := ZF.collection_exists_d zf φ η ω (by
    intro i hi
    obtain_dep ⟨Y, _, iy⟩ := seq.2.2 i hi
    let ρ := (((Definable.nilEnv B).push α).push t).push Y
    let ψ : BinarySchema 3 := { code := closedₛ labelEdge_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    obtain_dep ⟨h, graph, edge⟩ := name_rows_l M kp (ZF.separates_l zf) ψ ρ B L
    refine ⟨h, (law i h).mpr ⟨(name_unfold_l M (name_ops_l M zf) B h).mpr ?_, Y, iy, ?_⟩⟩
    · intro p hp
      obtain_dep ⟨s, a, sl, ab, key, _⟩ := (graph p).mp hp
      exact ⟨s, a, key, ab, L, sl, two.closed⟩
    intro s a
    exact (edge s a).trans (and_congr Iff.rfl (and_congr Iff.rfl
      (readₛ labelEdge_sat_l M Z.1 ((ρ.push s).push a) (.bound 4) (.bound 3) (.bound 2)
        (.bound 1) .newest))))
  obtain_dep ⟨f, hf, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := ω) (Y := X) cover
  have labels i h (ih : Entry_d M i h f) := (law i h).mp (pick i h ih)
  obtain_dep ⟨H, name⟩ := nseq_exists_l M zf row.base hf (fun i h ih => (labels i h ih).1)
  exact ⟨X, f, H, hf, labels, name⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
