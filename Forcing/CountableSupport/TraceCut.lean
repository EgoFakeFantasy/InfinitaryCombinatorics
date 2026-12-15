import TraceProject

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

variable (M : Structure.{u}) in
set_predicate TraceCut_d / traceCut_m (N E D Y) in M :=
  ⟪∀ x, x ∈ Y ↔ x ∈ N ∧ x ∈ E ∧ x ∈ D⟫

variable {ω χ I W N E D : M.Domain}

/-- Intersect a task with the trace inside the second hull. -/
theorem trace_cut (hull : Hsub_d pairs ω χ I W)
    (nw : M.mem N W) (ew : M.mem E W) (dw : M.mem D W) :
    ∃ Y, M.mem Y W ∧ TraceCut_d M N E D Y := by
  obtain_dep ⟨hw, reg, _, hh, _, _, J, _, S, model, sub, elem⟩ := hull
  have tr := ZF.h_transitive_l pairs zf hh
  let L := smdl_structure_l pairs (R := J) sub.source.2.1
  let Q := smdl_structure_l pairs (R := S) sub.target.2.1
  let f : Fin 3 → M.Domain := Fin.cases D (Fin.cases E (fun _ => N))
  have hf : ∀ i, M.mem (f i) W := Fin.cases dw (Fin.cases ew (fun _ => nw))
  let ρ : Env L 3 := ⟨fun i => ⟨f i, sub.subset _ (hf i)⟩, fun _ => ⟨N, sub.subset _ nw⟩⟩
  let η : Env Q 3 := ⟨fun i => ⟨f i, hf i⟩, fun _ => ⟨N, nw⟩⟩
  let φ : UnarySchema 3 := { code := closedₛ traceCut_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have law (Y : L.Domain) : φ.denote ρ Y ↔ TraceCut_d M N E D Y.val := by
    apply (UnarySchema.read_open _ _ ρ Y).trans
    apply (traceCut_sat_l L _ (.bound 3) (.bound 2) (.bound 1) .newest).trans
    let n : L.Domain := ⟨N, sub.subset _ nw⟩
    let e : L.Domain := ⟨E, sub.subset _ ew⟩
    let d : L.Domain := ⟨D, sub.subset _ dw⟩
    have mem := smem_member_l pairs sub.source model.2
    change TraceCut_d L n e d Y ↔ _
    constructor
    · intro h x
      by_cases hx : M.mem x I
      · let t : L.Domain := ⟨x, hx⟩
        exact (mem t Y).symm.trans ((h t).trans (and_congr (mem t n) (and_congr (mem t e) (mem t d))))
      exact iff_of_false (fun h => hx (tr _ Y.property x h)) (fun h => hx (tr _ n.property x h.1))
    intro h t
    exact (mem t Y).trans ((h t.val).trans
      (and_congr (mem t n).symm (and_congr (mem t e).symm (mem t d).symm)))
  obtain_dep ⟨A, inter⟩ := KP.intersection_exists_d kp E D
  obtain_dep ⟨Y, cut⟩ := KP.intersection_exists_d kp N A
  have cut' : TraceCut_d M N E D Y := fun x => (cut x).trans (and_congr Iff.rfl (inter x))
  have yi := ZF.h_subsets_l pairs zf reg.isLimitOrdinal hh (sub.subset N nw) Y
    (fun x h => ((cut x).mp h).1)
  obtain_dep ⟨U, hu⟩ := selem_witness_l pairs zf hw sub elem φ ρ η (fun _ => rfl)
    ⟨⟨Y, yi⟩, (law _).mpr cut'⟩
  exact ⟨U.val, U.property, (law _).mp hu⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
