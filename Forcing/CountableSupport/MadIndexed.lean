import MadTightCH
import MillerTrace

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mad

variable {w A I R : M.Domain}

/-- Reindex a countable family of positive rows. Filler rows use all of
ω; positivity of one nonempty indexed row suffices for these as well. -/
theorem OneHit_d.indexed (hit : OneHit_d pairs w A)
    (count : M.CardinalLessOrEqual pairs I w) (ne : ∃ u, M.mem u I)
    (pos : ∀ a, M.mem a I → ∀ i, M.mem i w → ∀ k, M.mem k w →
      ∀ L, M.MemberSubset L A → M.CardinalLessOrEqual pairs L k →
      ∃ m, M.mem m w ∧ M.mem i m ∧ Entry_d M a m R ∧ ∀ x, M.mem x L → ¬ M.mem m x) :
    ∃ X, M.mem X A ∧ ∀ a, M.mem a I → ∀ i, M.mem i w →
      ∃ m, M.mem m w ∧ M.mem i m ∧ M.mem m X ∧ Entry_d M a m R := by
  obtain_dep ⟨J, inj⟩ := count
  let η := (((Definable.nilEnv J).push J).push I).push R
  let φ : BinarySchema 3 := {
    code := closedₛ splitSlot_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law j m : φ.denote η j m ↔ SplitSlot_d M J I R j m :=
    readₛ splitSlot_sat_l M Z.1 ((η.push j).push m) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨Y, _, edge⟩ := name_rows_l M kp (ZF.separates_l zf) φ η w w
  obtain_dep ⟨X, xa, good⟩ := hit Y (by
    intro j hj i hi k hk L sub small
    by_cases used : ∃ a, M.mem a I ∧ Entry_d M a j J
    · obtain_dep ⟨a, ha, aj⟩ := used
      obtain_dep ⟨m, hm, im, am, out⟩ := pos a ha i hi k hk L sub small
      exact ⟨m, hm, im, (edge j m).mpr ⟨hj, hm, (law j m).mpr
        (fun b _ bj => inj.2 a b j aj bj ▸ am)⟩, out⟩
    obtain_dep ⟨u, hu⟩ := ne
    obtain_dep ⟨m, hm, im, _, out⟩ := pos u hu i hi k hk L sub small
    exact ⟨m, hm, im, (edge j m).mpr ⟨hj, hm, (law j m).mpr
      (fun a ha aj => (used ⟨a, ha, aj⟩).elim)⟩, out⟩)
  refine ⟨X, xa, fun a ha i hi => ?_⟩
  obtain_dep ⟨j, hj, aj⟩ := inj.1.2.2 a ha
  obtain_dep ⟨m, hm, im, mx, jm⟩ := good j hj i hi
  exact ⟨m, hm, im, mx, (law j m).mp ((edge j m).mp jm).2.2 a ha aj⟩

/-- One prescribed old member can be placed on the finite avoidance list. -/
theorem avoid_one (hw : M.IsOmega w) {X} (xa : M.mem X A) :
    ∃ k L, M.mem k w ∧ M.mem X L ∧ M.MemberSubset L A ∧ M.CardinalLessOrEqual pairs L k := by
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  obtain_dep ⟨k, succ, hk⟩ := hw.1.2 o ho
  obtain_dep ⟨L, unit⟩ := KP.exists_singleton kp X
  obtain_dep ⟨P, prod⟩ := ZF.exists_cartesianProduct zf pairs L k
  let ρ := (Definable.nilEnv P).push P
  let φ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  have law a b : φ.denote ρ a b ↔ Entry_d M a b P :=
    readₛ entry_sat_l M Z.1 ((ρ.push a).push b) (.bound 1) .newest (.bound 2)
  obtain_dep ⟨f, fn, _⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := L) (Y := k) (by
    intro a ha
    obtain_dep ⟨p, pair⟩ := (pairs).total a o
    exact ⟨o, succ.predecessor_mem,
      (law a o).mpr
        ⟨p, pair, (prod p).mpr ⟨a, ha, o, succ.predecessor_mem, pair⟩⟩⟩)
  refine ⟨k, L, hk, (unit X).mpr rfl, fun a ha => ((unit a).mp ha).symm ▸ xa,
    f, fn, fun a b _ h g => ?_⟩
  exact ((unit a).mp (fn.input_mem_of_pairMember h)).trans
    ((unit b).mp (fn.input_mem_of_pairMember g)).symm

end Mad

end InfinitaryCombinatorics.CountableSupport
