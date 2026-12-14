import QuotientTransfer

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable {ω Q V H K : M.Domain}

variable (M : Structure.{u}) in
set_predicate Step_d / step_m (V H K i p q) in M :=
  ⟪entry_sat_l(q, p, V) ∧ answer_sat_l(H, K, i, q)⟫

variable (M : Structure.{u}) in
set_predicate Chosen_d / chosen_m (F H i) in M :=
  ⟪∃ j q, Formula.satisfies_isSuccessor_iff(j, i) ∧ entry_sat_l(j, q, F) ∧ entry_sat_l(i, q, H)⟫

variable (M : Structure.{u}) in
set_predicate Possible_d / possible_m (ω Q V H p X) in M :=
  ⟪∀ n ∈ ω, ∃ q ∈ Q, entry_sat_l(q, p, V) ∧ ∀ i ∈ n, i ∈ X → entry_sat_l(i, q, H)⟫

include Z in
/-- One predicted real with every initial segment attainable below p.
The chain and all its decisions live in the model's own ω. -/
theorem predict (hw : M.IsOmega ω) (bits : Bits M ω Q V H K)
    {p} (hp : M.mem p Q) :
    ∃ Y, M.MemberSubset Y ω ∧ ∀ n, M.mem n ω → ∃ q, M.mem q Q ∧ Entry_d M q p V ∧
      ∀ i, M.mem i n → (M.mem i Y → Entry_d M i q H) ∧ (¬ M.mem i Y → Entry_d M i q K) := by
  let η := (((Definable.nilEnv V).push V).push H).push K
  let φ : UnarySchema (3+2) := {
    code := closedₛ step_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i a b : φ.denote ((η.push i).push a) b ↔ Step_d M V H K i a b :=
    readₛ step_sat_l M Z.1 (((η.push i).push a).push b)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F, fn, start, steps⟩ := ZFC.indexed_choice_l pairs Z φ η hw hp (by
    intro i a hi ha
    obtain_dep ⟨b, hb, ba, ans⟩ := bits.decide a ha i hi
    exact ⟨b, hb, (law i a b).mpr ⟨ba, ans⟩⟩)
  have advance i j a b ij ia jb := (law i a b).mp (steps i j a b ij ia jb)
  let ρ := (Definable.nilEnv V).push V
  let ψ : BinarySchema 1 := { code := closedₛ entry_m .newest (.bound 1) (.bound 2) }
  have rel a b : ψ.denote ρ a b ↔ Entry_d M b a V :=
    readₛ entry_sat_l M Z.1 ((ρ.push a).push b) .newest (.bound 1) (.bound 2)
  have chain := ZF.rel_chain_l pairs zf ψ ρ hw fn
    (fun a b c ha hb hc h g => (rel a c).mpr (bits.trans c b a hc hb ha
      ((rel b c).mp g) ((rel a b).mp h)))
    (fun i j a b ij ia jb => (rel a b).mpr (advance i j a b ij ia jb).1)
  let δ := ((Definable.nilEnv F).push F).push H
  let θ : UnarySchema 2 := { code := closedₛ chosen_m (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨Y, spec⟩ := ZF.separation_exists_d zf θ δ ω
  have hit i : M.mem i Y ↔ M.mem i ω ∧ Chosen_d M F H i :=
    (spec i).trans (and_congr Iff.rfl (readₛ chosen_sat_l M Z.1 (δ.push i)
      (.bound 2) (.bound 1) .newest))
  have ord := hw.isOrdinal kp
  refine ⟨Y, fun i h => ((hit i).mp h).1, fun n hn => ?_⟩
  obtain_dep ⟨q, hq, nq⟩ := fn.2.2 n hn
  have later j a (hj : M.mem j ω) (ja : Entry_d M j a F)
      (le : ¬ M.mem n j) : Entry_d M q a V := by
    rcases ord.wellOrder.linear.compare j hj n hn with eq | jn | nj
    · have same := Z.1.eq_of_same_members j n eq
      subst j
      exact fn.1.2 n q a nq ja ▸ bits.refl q hq
    · exact (rel a q).mp (chain j n a q jn ja nq)
    exact (le nj).elim
  obtain_dep ⟨o, empty, ho⟩ := hw.1.1
  refine ⟨q, hq, later o p ho (start o empty) (empty n), fun i hi => ?_⟩
  have iw := ord.transitive n hn i hi
  obtain_dep ⟨j, succ, hj⟩ := hw.1.2 i iw
  obtain_dep ⟨a, ha, ia⟩ := fn.2.2 i iw
  obtain_dep ⟨b, hb, jb⟩ := fn.2.2 j hj
  have qb := later j b hj jb (by
    intro nj
    rcases (succ n).mp nj with ni | eq
    · exact KP.mem_irrefl_d kp n ((ord.mem hn).transitive i hi n ni)
    exact KP.mem_irrefl_d kp n ((Z.1.eq_of_same_members n i eq).symm ▸ hi))
  have down := bits.down b q hb hq qb i
  constructor
  · intro h
    obtain_dep ⟨_, k, r, next, kr, ir⟩ := (hit i).mp h
    have same := next.eq Z.1 succ
    subst k
    exact down.1 (fn.1.2 j r b kr jb ▸ ir)
  intro no
  exact down.2 ((advance i j a b succ ia jb).2.resolve_left
    (fun yes => no ((hit i).mpr ⟨iw, j, b, succ, jb, yes⟩)))

/-- The finite approximation alternative used in Blass–Shelah §4.
The chosen member of D is independent of the requested length. -/
theorem possible_side (hw : M.IsOmega ω) (bits : Bits M ω Q V H K)
    {D p} (base : PBase_d pairs ω D) (hp : M.mem p Q) :
    ∃ X, M.mem X D ∧ (Possible_d M ω Q V H p X ∨ Possible_d M ω Q V K p X) := by
  obtain_dep ⟨Y, sub, attainable⟩ := predict Z hw bits hp
  obtain_dep ⟨X, xd, side⟩ := base.2.1 Y sub
  refine ⟨X, xd, ?_⟩
  rcases side with yes | no
  · refine Or.inl fun n hn => ?_
    obtain_dep ⟨q, hq, qp, good⟩ := attainable n hn
    exact ⟨q, hq, qp, fun i hi ix => (good i hi).1 (yes i ix)⟩
  refine Or.inr fun n hn => ?_
  obtain_dep ⟨q, hq, qp, good⟩ := attainable n hn
  exact ⟨q, hq, qp, fun i hi ix => (good i hi).2 (no i ix)⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
