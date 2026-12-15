import BasePreservation

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable (M : Structure.{u}) in
set_predicate TraceDense_d / traceDense_m (B R N E) in M :=
  ⟪∀ p ∈ B, p ∈ N → ∃ q ∈ B, q ∈ N ∧ q ∈ E ∧ entry_sat_l(q, p, R)⟫

variable (M : Structure.{u}) in
set_predicate TraceMaster_d / traceMaster_m (B R N W m) in M :=
  ⟪m ∈ B ∧ ∀ E ∈ W, traceDense_sat_l(B, R, N, E) →
    ∀ r, below_sat_l(B, R, B, r, m) → ∃ q ∈ B, q ∈ N ∧ q ∈ E ∧ cmp_sat_l(B, R, B, r, q)⟫

variable {ω B R N W E m : M.Domain}

include Z in
theorem trace_generic {U} (gen : Generic_d M B R B U) (gm : U m)
    (master : TraceMaster_d M B R N W m) (ew : M.mem E W) (dense : TraceDense_d M B R N E) :
    ∃ q, M.mem q N ∧ M.mem q E ∧ U q := by
  let ρ := ((((Definable.nilEnv B).push B).push E).push N).push R
  let φ : UnarySchema 4 := {
    code := closedₛ .existsE (.conj (.mem .newest (.bound 5)) (.conj (.mem .newest (.bound 4))
      (.conj (.mem .newest (.bound 3)) (entry_m (.bound 1) .newest (.bound 2))))) }
  have law p : φ.denote ρ p ↔ ∃ s, M.mem s B ∧ M.mem s E ∧ M.mem s N ∧ Entry_d M p s R := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, entry_sat_l M Z.1]
    rfl
  obtain_dep ⟨p, gp, s, sb, se, sn, ps⟩ := generic_pick_l zf gen ⟨4, φ, ρ, law⟩ gm (by
    intro r hr
    obtain_dep ⟨s, sb, sn, se, p, pr, ps⟩ := master.2 E ew dense r hr
    exact ⟨p, pr, s, sb, se, sn, ps⟩)
  exact ⟨s, sn, se, gen.upward p s gp sb ps⟩

theorem trace_of_generics (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (O : Cond_order_d M B R B) (hm : M.mem m B)
    (meet : ∀ U, Generic_d M B R B U → U m → ∀ E, M.mem E W → TraceDense_d M B R N E →
      ∃ q, M.mem q N ∧ M.mem q E ∧ U q) : TraceMaster_d M B R N W m := by
  refine ⟨hm, fun E ew dense r hr => ?_⟩
  obtain_dep ⟨G, g, gr⟩ := internal_generic_l O enum onto hr.1 hr.2.1
  obtain_dep ⟨q, qn, qe, gq⟩ := meet G g (g.upward r m gr hm hr.2.2) E ew dense
  obtain_dep ⟨s, gs, sr, sq⟩ := g.directed r q gr gq
  exact ⟨q, (g.proper q gq).1, qn, qe, s, ⟨(g.proper s gs).1, (g.proper s gs).2, sr⟩, sq⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
