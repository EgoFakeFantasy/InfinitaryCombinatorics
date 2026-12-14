import MillerPrediction

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Miller
open YesMetaZFC.SetTheory.Descriptive
variable {ω A T S : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ValidFan_d / validFan_m (ω N P t V) in M using I :=
  ⟪coneClosed_sat_l(N, V) ∧ fan_sat_l(ω, P, t, V)⟫

variable (M : Structure.{u}) in
set_predicate Positive_d / positive_m (A H F i) in M :=
  ⟪∃ j V, Formula.satisfies_isSuccessor_iff(j, i) ∧ entry_sat_l(j, V, F) ∧
    ∀ Q ∈ V, mark_sat_l(A, H, i, Q)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Predict_d / predict_m (ω A N H P t Y) in M using I :=
  ⟪∀ i ∈ ω, ∀ n ∈ ω, ∃ m ∈ ω, n ∈ m ∧ ∃ w ∈ P, fseq_end_sat_l(ω, w, t, m) ∧
    ∃ Q ∈ N, narrow_sat_l(P, w, Q) ∧
    ∀ x ∈ i, (x ∈ Y → mark_sat_l(A, H, x, Q)) ∧ (¬ x ∈ Y → off_sat_l(A, H, x, Q))⟫

variable {N H p t : M.Domain}

/-- Build a limit of finite decisions above a splitting node without
taking any external sequence of elements of the model. -/
theorem predict (hw : M.IsOmega ω) (dec : Deciding M ω A H N) (pn : M.mem p N)
    (split : Split_d pairs ω p t) :
    ∃ Y, M.MemberSubset Y ω ∧ Predict_d pairs ω A N H p t Y := by
  obtain_dep ⟨B, power⟩ := ZF.exists_powerSet zf N
  let η := ((((Definable.nilEnv N).push ω).push N).push p).push t
  let ψ : UnarySchema 4 := { code := closedₛ validFan_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨X, set⟩ := ZF.separation_exists_d zf ψ η B
  have valid V : M.mem V X ↔ M.MemberSubset V N ∧ ValidFan_d pairs ω N p t V :=
    (set V).trans (and_congr (power V) (readₛ validFan_sat_l pairs Z.1 (η.push V)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest))
  have init : M.mem N X := by
    refine (valid N).mpr ⟨fun _ h => h, fun _ _ _ h _ => h, fun n hn => ?_⟩
    obtain_dep ⟨m, hm, nm, w, wp, ext⟩ := split n hn
    exact ⟨m, hm, nm, w, wp, ext, dec.cones p pn w wp⟩
  let ρ := ((Definable.nilEnv H).push A).push H
  let φ : UnarySchema (2+2) := { code := closedₛ solidStep_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i V U : φ.denote ((ρ.push i).push V) U ↔ SolidStep_d M A H i V U :=
    readₛ solidStep_sat_l M Z.1 (((ρ.push i).push V).push U)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F, fn, _, steps⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw init (by
    intro i V hi hv
    obtain ⟨vn, closed, fan⟩ := (valid V).mp hv
    obtain_dep ⟨U, un, uc, uf, step⟩ := fan_step Z hw dec vn closed fan hi
    exact ⟨U, (valid U).mpr ⟨un, uc, uf⟩, (read i V U).mpr step⟩)
  have step i j V U ij iv ju := (read i V U).mp (steps i j V U ij iv ju)
  let χ : BinarySchema 0 := { code := closedₛ Formula.subset .newest (.bound 1) }
  have rel V U : χ.denote (Definable.nilEnv N) V U ↔ M.MemberSubset U V :=
    readₛ Formula.satisfies_subset_iff (((Definable.nilEnv N).push V).push U) .newest (.bound 1)
  have chain := ZF.rel_chain_l pairs zf χ (Definable.nilEnv N) hw fn
    (fun a b c _ _ _ h g => (rel a c).mpr (go ((rel b c).mp g) ((rel a b).mp h)))
    (fun i j V U ij iv ju => (rel V U).mpr (step i j V U ij iv ju).1)
  let θ : UnarySchema 3 := { code := closedₛ positive_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨Y, spec⟩ := ZF.separation_exists_d zf θ (ρ.push F) ω
  have bit x : M.mem x Y ↔ M.mem x ω ∧ Positive_d M A H F x :=
    (spec x).trans (and_congr Iff.rfl (readₛ positive_sat_l M Z.1 ((ρ.push F).push x)
      (.bound 3) (.bound 2) (.bound 1) .newest))
  refine ⟨Y, fun x h => ((bit x).mp h).1, fun i hi n hn => ?_⟩
  obtain_dep ⟨V, hv, iv⟩ := fn.2.2 i hi
  obtain_dep ⟨m, hm, nm, w, wp, ext, Q, qv, narrow⟩ := ((valid V).mp hv).2.2 n hn
  refine ⟨m, hm, nm, w, wp, ext, Q, ((valid V).mp hv).1 Q qv, narrow, fun x xi => ?_⟩
  have ord := hw.isOrdinal kp
  have hx := ord.transitive i hi x xi
  obtain_dep ⟨j, xj, hj⟩ := hw.1.2 x hx
  obtain_dep ⟨U, _, ju⟩ := fn.2.2 j hj
  have qu : M.mem Q U := by
    rcases ord.wellOrder.linear.compare j hj i hi with eq | ji | ij
    · have same := Z.1.eq_of_same_members j i eq
      subst j
      exact (fn.1.2 i V U iv ju) ▸ qv
    · exact (rel U V).mp (chain j i U V ji ju iv) Q qv
    rcases (xj i).mp ij with ix | eq
    · exact (KP.mem_irrefl_d kp i ((ord.mem hi).transitive x xi i ix)).elim
    · exact (KP.mem_irrefl_d kp i ((Z.1.eq_of_same_members x i (fun a => (eq a).symm)) ▸ xi)).elim
  constructor
  · intro xy
    obtain_dep ⟨_, k, D, xk, kd, yes⟩ := (bit x).mp xy
    have same := xk.eq Z.1 xj
    subst k
    exact yes Q ((fn.1.2 j U D ju kd) ▸ qu)
  intro no
  obtain_dep ⟨R, _, xr⟩ := fn.2.2 x hx
  rcases (step x j R U xj xr ju).2 with yes | off
  · exact (no ((bit x).mpr ⟨hx, j, U, xj, ju, yes⟩)).elim
  exact off Q qu

end Miller

end InfinitaryCombinatorics.CountableSupport
