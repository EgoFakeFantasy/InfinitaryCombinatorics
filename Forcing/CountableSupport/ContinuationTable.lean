import ContinuationTruth

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable {ω A α B R b D V H : M.Domain}

def Continuations (ω A B R b D V H J : M.Domain) : Prop :=
  ∀ p X y, M.mem p D → M.mem X A → (pairs).Codes y p X →
    ∀ U, Generic_d M B R B U →
      ((∃ s, U s ∧ Entry_d M y s J) ↔
        (Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω A b B R U →
          Possible M ω B D V H p X U))

/-- One table in the ground for all candidate conditions and all base
members. The generic only enters when interpreting the right column. -/
theorem continuation_table (row : Row_stage_d M α B R b) (ω A D V H : M.Domain) :
    ∃ J, Continuations Z ω A B R b D V H J := by
  obtain_dep ⟨w, cw, _⟩ := zf_check_l M zf row.base ω
  obtain_dep ⟨a, ca, _⟩ := zf_check_l M zf row.base A
  obtain_dep ⟨c, cc, _⟩ := zf_check_l M zf row.base B
  obtain_dep ⟨d, cd, _⟩ := zf_check_l M zf row.base D
  obtain_dep ⟨v, cv, _⟩ := zf_check_l M zf row.base V
  obtain_dep ⟨h, ch, _⟩ := zf_check_l M zf row.base H
  obtain_dep ⟨t, gt⟩ := gname_exists_l zf row.base
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs D A
  let ρ := ((((((((((Definable.nilEnv w).push w).push a).push c).push d).push v).push h).push t).push B).push R).push b
  let es : Fin 8 → Term 13 := Fin.cases .newest (Fin.cases (.bound 6) (Fin.cases (.bound 7)
    (Fin.cases (.bound 8) (Fin.cases (.bound 9) (Fin.cases (.bound 10)
      (Fin.cases (.bound 11) (fun _ => .bound 12)))))))
  have fc := force_at_closed_l continueFormula es (.bound 5) (.bound 4) (.bound 5) (.bound 1)
    continue_closed (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))))) rfl rfl rfl rfl
  let ψ : BinarySchema 10 := {
    code := closedₛ[⟨check_m_freeClosed _ _ _ rfl rfl rfl, fc⟩] .existsE
      (.conj (check_m (.bound 3) (.bound 2) .newest)
        (force_at_m continueFormula es (.bound 5) (.bound 4) (.bound 5) (.bound 1))) }
  obtain_dep ⟨J, _, graph⟩ := name_rows_l M kp (ZF.separates_l zf) ψ ρ B W
  refine ⟨J, fun p X y hp xa pair U gen => ?_⟩
  have law s : Entry_d M y s J ↔ M.mem y W ∧ M.mem s B ∧
      ∃ z, Check_d M b y z ∧ Forces_d M B R B continueFormula (denialEnv w a c d v h t z) s := by
    refine (graph y s).trans (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    simp only [ψ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      check_sat_l M Z.1, force_at_sat_l]
    refine exists_congr fun z => and_congr Iff.rfl ?_
    have env : (⟨fun j => (es j).eval (((ρ.push y).push s).push z),
        fun _ => w⟩ : Env M 8) = denialEnv w a c d v h t z := by
      rw [Env.mk.injEq]
      exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))))))), rfl⟩
    exact iff_of_eq (congrArg (fun η => Forces_d M B R B continueFormula η s) env)
  constructor
  · rintro ⟨s, gs, ys⟩
    obtain_dep ⟨_, _, z, cy, forced⟩ := (law s).mp ys
    exact (continue_truth Z row gen cw ca cc cd cv ch gt pair cy).mp ⟨s, gs, forced⟩
  intro ok
  obtain_dep ⟨z, cy, _⟩ := zf_check_l M zf row.base y
  obtain_dep ⟨s, gs, forced⟩ := (continue_truth Z row gen cw ca cc cd cv ch gt pair cy).mpr ok
  exact ⟨s, gs, (law s).mpr ⟨(prod y).mpr ⟨p, hp, X, xa, pair⟩, (gen.proper s gs).1, z, cy, forced⟩⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
