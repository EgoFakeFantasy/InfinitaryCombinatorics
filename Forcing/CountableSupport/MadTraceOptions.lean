import MadIndexed

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mad

open RowQuotient

variable (M : Structure.{u}) in
set_predicate Offered_d / offered_m (D V H u m) in M :=
  ⟪∃ q j, kpair_sat_l(u, q, j) ∧
    ∃ r ∈ D, entry_sat_l(r, q, V) ∧ rowHit_sat_l(H, j, m, r)⟫

/-- Below every refinement, the possible entries in a row evade any
internally finite list. The options are in the full order, not merely
at the current node. -/
def Rich (w A D V H p : M.Domain) : Prop :=
  ∀ q, M.mem q D → Entry_d M q p V → ∀ j, M.mem j w → ∀ i, M.mem i w →
    ∀ k, M.mem k w → ∀ L, M.MemberSubset L A → M.CardinalLessOrEqual pairs L k →
    ∃ r, M.mem r D ∧ Entry_d M r q V ∧ ∃ m, M.mem m w ∧ M.mem i m ∧
      RowHit_d M H j m r ∧ ∀ x, M.mem x L → ¬ M.mem m x

variable {w A D V H p N : M.Domain}

/-- Include the entire countable range of the positive decision table
among the initial hull parameters. This does not require any closure
of the hull under externally countable sequences. -/
theorem sections (hw : M.IsOmega w) (D H : M.Domain) :
    ∃ E, M.CardinalLessOrEqual pairs E w ∧ ∀ j, M.mem j w → ∀ m, M.mem m w →
      ∃ Y, M.mem Y E ∧ ∀ r, M.mem r Y ↔ M.mem r D ∧ RowHit_d M H j m r := by
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs w w
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have small := ZF.countable_product_l pairs zf hw refl refl prod
  let η := (Definable.nilEnv H).push H
  let φ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  obtain_dep ⟨f, _, fn, graph⟩ := request_graph Z φ η W D (fun i r => Entry_d M i r H)
    (fun i r => readₛ entry_sat_l M Z.1 ((η.push i).push r) (.bound 1) .newest (.bound 2))
  obtain_dep ⟨E, ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  refine ⟨E, small_range Z (hw.isOrdinal kp) small fn.1 fn.2.1 ran, fun j hj m hm => ?_⟩
  obtain_dep ⟨u, pair⟩ := (pairs).total j m
  obtain_dep ⟨Y, _, uy⟩ := fn.2.2 u ((prod u).mpr ⟨j, hj, m, hm, pair⟩)
  refine ⟨Y, (ran Y).mpr ⟨u, uy⟩, fun r => (graph u Y uy r).trans (and_congr Iff.rfl ?_)⟩
  constructor
  · exact fun h => ⟨u, pair, h⟩
  rintro ⟨v, code, vr⟩
  exact kpair_unique_l M Z.1 code pair ▸ vr

variable (M : Structure.{u}) in
set_predicate InLiveCone_d / inLiveCone_m (D V p q) in M :=
  ⟪q ∈ D ∧ entry_sat_l(q, p, V)⟫

/-- One old member works simultaneously for every relevant condition
of the countable hull and every row, before choosing a master condition. -/
theorem select_member (hw : M.IsOmega w) (hit : OneHit_d pairs w A)
    (rich : Rich Z w A D V H p) (cnt : M.CardinalLessOrEqual pairs N w)
    (pd : M.mem p D) (pn : M.mem p N) (pp : Entry_d M p p V) :
    ∃ X, M.mem X A ∧ ∀ q, M.mem q D → M.mem q N → Entry_d M q p V →
      ∀ j, M.mem j w → ∀ i, M.mem i w →
      ∃ m, M.mem m w ∧ M.mem i m ∧ M.mem m X ∧
        ∃ r, M.mem r D ∧ Entry_d M r q V ∧ RowHit_d M H j m r := by
  let ρ := (((Definable.nilEnv p).push D).push V).push p
  let ψ : UnarySchema 3 := { code := closedₛ inLiveCone_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨Q, cut⟩ := ZF.separation_exists_d zf ψ ρ N
  have elig q : M.mem q Q ↔ M.mem q N ∧ InLiveCone_d M D V p q :=
    (cut q).trans (and_congr Iff.rfl
      (readₛ inLiveCone_sat_l M Z.1 (ρ.push q) (.bound 3) (.bound 2) (.bound 1) .newest))
  obtain_dep ⟨f, fn⟩ := cnt
  obtain_dep ⟨g, gn⟩ := ZF.exists_inclusionInjection zf pairs
    (show M.MemberSubset Q N from fun q hq => ((elig q).mp hq).1)
  obtain_dep ⟨I, prod⟩ := ZF.exists_cartesianProduct zf pairs Q w
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have small := ZF.countable_product_l pairs zf hw (ZF.exists_compositionInjection zf pairs gn fn) refl prod
  let η := (((Definable.nilEnv H).push D).push V).push H
  let φ : BinarySchema 3 := {
    code := closedₛ offered_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law u m : φ.denote η u m ↔ Offered_d M D V H u m :=
    readₛ offered_sat_l M Z.1 ((η.push u).push m) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨R, _, edge⟩ := name_rows_l M kp (ZF.separates_l zf) φ η w I
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  obtain_dep ⟨v, po⟩ := (pairs).total p o
  have ne := (prod v).mpr ⟨p, (elig p).mpr ⟨pn, pd, pp⟩, o, ho, po⟩
  obtain_dep ⟨X, xa, all⟩ := OneHit_d.indexed Z hit (R := R) small ⟨v, ne⟩ (by
    intro u hu i hi k hk L sub size
    obtain_dep ⟨q, hq, j, hj, pair⟩ := (prod u).mp hu
    obtain ⟨_, qd, qp⟩ := (elig q).mp hq
    obtain_dep ⟨r, rd, rq, m, hm, im, yes, escape⟩ := rich q qd qp j hj i hi k hk L sub size
    exact ⟨m, hm, im, (edge u m).mpr ⟨hu, hm,
      (law u m).mpr ⟨q, j, pair, r, rd, rq, yes⟩⟩, escape⟩)
  refine ⟨X, xa, fun q qd qn qp j hj i hi => ?_⟩
  obtain_dep ⟨u, pair⟩ := (pairs).total q j
  obtain_dep ⟨m, hm, im, mx, um⟩ := all u ((prod u).mpr
    ⟨q, (elig q).mpr ⟨qn, qd, qp⟩, j, hj, pair⟩) i hi
  obtain_dep ⟨q', j', pair', r⟩ := (law u m).mp ((edge u m).mp um).2.2
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
  exact ⟨m, hm, im, mx, r⟩

end Mad

end InfinitaryCombinatorics.CountableSupport
