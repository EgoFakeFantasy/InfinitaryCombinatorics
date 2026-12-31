import HullRaw
import HullChoice

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable {ω δ F T b γ D V : M.Domain}

/-- One ground function assigns the continuation tables to all
earlier rows. Membership in a hull will follow by evaluation. -/
theorem row_tables (sys : Row_system_d pairs δ F T b) (hd : Entry_d M γ D F)
    (ω A V H : M.Domain) :
    ∃ L, M.IsSetFunction pairs L ∧ ∀ i, M.mem i γ → ∀ B R, Entry_d M i B F → Entry_d M i R T →
      ∃ J, Entry_d M i J L ∧ Continuations Z ω A B R b D V H J := by
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs D A
  let ρ := (((((((((Definable.nilEnv b).push F).push T).push ω).push A).push b).push D).push V).push H).push W
  let ψ : BinarySchema 9 := {
    code := closedₛ[⟨entry_m_freeClosed _ _ _ rfl rfl rfl, entry_m_freeClosed _ _ _ rfl rfl rfl,
      raw_m_freeClosed (n := 0) continueFormula _ _ _ _ _ _ _ _ _ _ _ continue_closed
        (fun i => Fin.elim0 i) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩] .existsE (.existsE (.conj (entry_m (.bound 3) (.bound 1) (.bound 12))
      (.conj (entry_m (.bound 3) .newest (.bound 11))
        (raw_m (n := 0) continueFormula (Surface.sp_nil_m 13) (.bound 10) (.bound 9) (.bound 1) .newest
          (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 2))))) }
  let rel i J := ∃ B R, Entry_d M i B F ∧ Entry_d M i R T ∧
    Raw_d (n := 0) continueFormula (Definable.nilEnv b) ω A B R b D V H W J
  have law i J : ψ.denote ρ i J ↔ rel i J := by
    simp only [ψ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      entry_sat_l M Z.1, raw_sat_l Z.1, rel, raw_spec Z.1]
    rfl
  obtain_dep ⟨L, fn, hit⟩ := select_class Z ψ ρ rel law γ (by
    intro i hi
    obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z sys hd hi
    obtain_dep ⟨J, hJ⟩ := raw_table Z (sys.stages i B R hb hr).base R ω A D V H W
    exact ⟨J, B, R, hb, hr, (raw_spec Z.1 _ _ _ _ _ _ _ _ _ _ _).mpr hJ⟩)
  refine ⟨L, fn, fun i hi B R hb hr => ?_⟩
  obtain_dep ⟨J, ij, C, S, hc, hs, good⟩ := hit i hi
  have eq := sys.conditions.2.1.2 i B C hb hc
  have same := sys.relations.2.1.2 i R S hr hs
  subst C S
  obtain_dep ⟨_, _, _, _, _, _, _, cw, ca, cc, cd, cv, ch, gt, raw⟩ :=
    (raw_spec Z.1 _ _ _ _ _ _ _ _ _ _ _).mp good
  exact ⟨J, ij, of_raw_table Z (sys.stages i B R hb hr) prod cw ca cc cd cv ch gt raw⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
