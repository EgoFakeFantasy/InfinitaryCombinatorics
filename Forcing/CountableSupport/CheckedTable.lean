import MillerSuccessor
import FamilyReading

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Miller

variable (P : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (φ : Formula 1 2)
    (read : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η φ ↔ P N C (η.bound 1) (η.bound 0))

noncomputable def checkEnv (w x : M.Domain) : Env M 2 :=
  ⟨Fin.cases x (fun _ => w), fun _ => w⟩

include Z in
/-- Record positive forcing decisions for a fixed formula at every row.
The two names are the same throughout the iteration. -/
theorem check_table (closed : φ.FreeClosed) (F K w x γ D : M.Domain) :
    ∃ H, ∀ i p, Entry_d M i p H ↔ M.mem i γ ∧ M.mem p D ∧
      ∃ B R, Entry_d M i B F ∧ Entry_d M i R K ∧ M.mem p B ∧
        Forces_d M B R B φ (checkEnv w x) p := by
  let ρ := ((((Definable.nilEnv w).push w).push x).push F).push K
  let es : Fin 2 → Term 8 := Fin.cases (.bound 6) (fun _ => .bound 7)
  have fc := force_at_closed_l φ es (.bound 1) .newest (.bound 1) (.bound 2) closed
    (Fin.cases rfl (fun _ => rfl)) rfl rfl rfl rfl
  let ψ : BinarySchema 4 := { code := closedₛ[⟨entry_m_freeClosed _ _ _ rfl rfl rfl,
    entry_m_freeClosed _ _ _ rfl rfl rfl, ⟨rfl, rfl⟩, fc⟩] .existsE (.existsE
      (.conj (entry_m (.bound 3) (.bound 1) (.bound 5))
        (.conj (entry_m (.bound 3) .newest (.bound 4))
          (.conj (.mem (.bound 2) (.bound 1))
            (force_at_m φ es (.bound 1) .newest (.bound 1) (.bound 2)))))) }
  obtain_dep ⟨H, _, graph⟩ := name_rows_l M kp (ZF.separates_l zf) ψ ρ D γ
  refine ⟨H, fun i p => (graph i p).trans ?_⟩
  simp only [ψ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    entry_sat_l M Z.1, Formula.satisfies_mem_iff, force_at_sat_l]
  have env B R : (⟨fun j => (es j).eval ((((ρ.push i).push p).push B).push R),
      fun _ => w⟩ : Env M 2) = checkEnv w x := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)), rfl⟩
  refine and_congr_right (fun _ => and_congr_right (fun _ => exists_congr fun B =>
    exists_congr fun R => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_))
  exact iff_of_eq (congrArg (fun η => Forces_d M B R B φ η p) (env B R))

include read in
theorem checked_truth (closed : φ.FreeClosed) {ω X b B R w x : M.Domain} {U : M.Domain → Prop}
    (O : Cond_order_d M B R B) (gen : Generic_d M B R B U) (gb : U b)
    (cw : Check_d M b ω w) (cx : Check_d M b X x) :
    CheckedAt Z P ω X b B R U ↔ ∃ p, U p ∧ Forces_d M B R B φ (checkEnv w x) p := by
  obtain_dep ⟨e, chk, _, _⟩ := check_map_l O zf gen gb
  have ez := preserves_zfc_l O Z gen
  have truth := (forcing_truth_l O zf gen φ closed (checkEnv w x) (checkEnv (e ω) (e X)) (by
    intro t
    cases t with
    | free => exact chk ω w cw
    | bound i => exact Fin.cases (chk X x cx) (fun _ => chk ω w cw) i)).trans
    (read _ ez (checkEnv (e ω) (e X)))
  constructor
  · rintro ⟨_, f, cf, good⟩
    have eq : f = e := by
      funext a
      obtain_dep ⟨s, hs, _⟩ := zf_check_l M zf (gen.proper b gb).1 a
      exact qval_unique_l (cf a s hs) (chk a s hs)
    subst f
    exact truth.mpr good
  exact fun h => ⟨ez, e, chk, truth.mp h⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
