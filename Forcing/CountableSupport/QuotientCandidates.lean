import QuotientStability
import PPointLevels
import YesMetaZFC.SetTheory.CumulativeOmega

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

/- A request is just a finite set of positive bits. This avoids
choosing values at positions outside the proposed homogeneous set.
T relates a candidate q to its possible continuation sets C. -/
variable (M : Structure.{u}) in
set_predicate Covers_d / covers_m (V H p Z₀ q) in M :=
  ⟪entry_sat_l(q, p, V) ∧ ∀ i ∈ Z₀, entry_sat_l(i, q, H)⟫

variable (M : Structure.{u}) in
set_predicate Match_d / match_m (A Q V H p T W Z₀) in M :=
  ⟪(∃ q ∈ Q, covers_sat_l(V, H, p, Z₀, q)) →
    ∃ q ∈ Q, covers_sat_l(V, H, p, Z₀, q) ∧ ∃ C ∈ A, entry_sat_l(q, C, T) ∧ W ⊆ C⟫

variable (M : Structure.{u}) in
set_predicate Pool_d / pool_m (A Q V H p T L) in M :=
  ⟪∃ W ∈ A, ∀ Z₀ ∈ L, match_sat_l(A, Q, V, H, p, T, W, Z₀)⟫

variable (M : Structure.{u}) in
set_predicate Window_d / window_m (A Q V H p T n W) in M :=
  ⟪∀ Z₀, Z₀ ⊆ n → match_sat_l(A, Q, V, H, p, T, W, Z₀)⟫

variable {ω A Q V H p T : M.Domain}

theorem narrow {W X U} (good : Match_d M A Q V H p T W U) (sub : M.MemberSubset X W) :
    Match_d M A Q V H p T X U := by
  intro hit
  obtain_dep ⟨q, hq, cover, C, ca, qc, wc⟩ := good hit
  exact ⟨q, hq, cover, C, ca, qc, fun i hi => wc i (sub i hi)⟩

/-- A common refinement for the continuation sets of all attainable
requests of a given length. This uses finite induction in the model. -/
theorem window (hw : M.IsOmega ω) (base : PBase_d pairs ω A)
    (total : ∀ q, M.mem q Q → Entry_d M q p V → ∃ C, M.mem C A ∧ Entry_d M q C T)
    {n} (hn : M.mem n ω) (H : M.Domain) : ∃ W, M.mem W A ∧ Window_d M A Q V H p T n W := by
  obtain_dep ⟨P, pow⟩ := ZF.exists_powerSet zf n
  have fin := ZF.finite_power_l zf pairs hw
    ⟨n, hn, ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩ pow
  let η := ((((((Definable.nilEnv A).push A).push Q).push V).push H).push p).push T
  let φ : UnarySchema 6 := {
    code := closedₛ pool_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law L : φ.denote η L ↔ Pool_d M A Q V H p T L :=
    readₛ pool_sat_l M Z.1 (η.push L) (.bound 6) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest
  have pool : Pool_d M A Q V H p T P := by
    apply (law P).mp
    apply ZF.finite_ind_l pairs zf hw φ η _ _ P fin
    · intro E empty
      obtain_dep ⟨W, wa, _⟩ := base.2.1 ω (fun _ h => h)
      exact (law E).mpr ⟨W, wa, fun U h => (empty U h).elim⟩
    intro L U R _ ih add
    obtain_dep ⟨W, wa, good⟩ := (law L).mp ih
    apply (law R).mpr
    by_cases hit : ∃ q, M.mem q Q ∧ Covers_d M V H p U q
    · obtain_dep ⟨q, hq, cover⟩ := hit
      obtain_dep ⟨C, ca, qc⟩ := total q hq cover.1
      obtain_dep ⟨Y, ya, yw, yc, _⟩ := base.2.2.1 W wa C ca n hn
      refine ⟨Y, ya, fun S hs => ?_⟩
      rcases (add S).mp hs with sl | rfl
      · exact narrow (good S sl) yw
      exact fun _ => ⟨q, hq, cover, C, ca, qc, yc⟩
    refine ⟨W, wa, fun S hs => ?_⟩
    rcases (add S).mp hs with sl | rfl
    · exact good S sl
    exact fun h => (hit h).elim
  obtain_dep ⟨W, wa, good⟩ := pool
  exact ⟨W, wa, fun U hu => good U ((pow U).mpr hu)⟩

/-- Choose all levels before choosing the diagonal member. -/
theorem windows (hw : M.IsOmega ω) (base : PBase_d pairs ω A)
    (total : ∀ q, M.mem q Q → Entry_d M q p V → ∃ C, M.mem C A ∧ Entry_d M q C T)
    (H : M.Domain) : ∃ L, M.IsSetFunctionFromTo pairs L ω A ∧
      ∀ n W, Entry_d M n W L → Window_d M A Q V H p T n W := by
  let η := ((((((Definable.nilEnv A).push A).push Q).push V).push H).push p).push T
  let φ : BinarySchema 6 := {
    code := closedₛ window_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law n W : φ.denote η n W ↔ Window_d M A Q V H p T n W :=
    readₛ window_sat_l M Z.1 ((η.push n).push W) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨L, funL, good⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := ω) (Y := A) (by
    intro n hn
    obtain_dep ⟨W, wa, fit⟩ := window Z hw base total hn H
    exact ⟨W, wa, (law n W).mpr fit⟩)
  exact ⟨L, funL, fun n W nw => (law n W).mp (good n W nw)⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
