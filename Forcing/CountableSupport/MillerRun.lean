import MillerFront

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

variable {N J L K X H p q : M.Domain}

variable (M : Structure.{u}) in
set_predicate Refines_d / refines_m (L K) in M :=
  ⟪(∀ t P, entry_sat_l(t, P, L) → (∃ v Q, entry_sat_l(v, Q, K) ∧ t ⊆ v)) ∧
    (∀ v Q, entry_sat_l(v, Q, K) → (∃ t P, entry_sat_l(t, P, L) ∧ t ⊆ v ∧ Q ⊆ P))⟫

variable (M : Structure.{u}) in
set_predicate InTree_d / inTree_m (H x) in M :=
  ⟪∃ i L t P, entry_sat_l(i, L, H) ∧ entry_sat_l(t, P, L) ∧ x ⊆ t⟫

/-- The entire system of fronts is one set of the ground model. -/
structure Run (I : kpair_convention_l.Interpretation M) (ω A T N J X H p : M.Domain) : Prop where
  seq : M.IsSetFunctionFromTo I H ω X
  valid : ∀ i L, Entry_d M i L H → Front_d I ω A N L
  start : ∀ o, (∀ x, ¬ M.mem x o) → ∃ L t, Entry_d M o L H ∧
    ∀ u Q, Entry_d M u Q L ↔ u = t ∧ Q = p
  step : ∀ i j L K, M.SuccessorOf j i → Entry_d M i L H → Entry_d M j K H →
    Advance_d I ω A T J i L K
  chain : ∀ i j L K, M.mem i j → Entry_d M i L H → Entry_d M j K H → Refines_d M L K

theorem refine_step (hw : M.IsOmega ω) {i} (next : Advance_d pairs ω A T J i L K) :
    Refines_d M L K := by
  constructor
  · intro t P tp
    obtain_dep ⟨o, _, ho⟩ := hw.1.1
    obtain_dep ⟨_, _, _, w, v, Q, ext, wv, hit⟩ := next.1 t P tp o ho
    exact ⟨v, Q, hit, go (Fseq_end_d.subset_l pairs ext) wv⟩
  · intro v Q vq
    obtain_dep ⟨_, t, P, a, w, tp, ext, wv, qp, _⟩ := next.2 v Q vq
    exact ⟨t, P, tp, go (Fseq_end_d.subset_l pairs ext) wv, qp⟩

theorem refine_trans {B : M.Domain} (a : Refines_d M L K) (b : Refines_d M K B) :
    Refines_d M L B := by
  constructor
  · intro t P tp
    obtain_dep ⟨v, Q, vq, tv⟩ := a.1 t P tp
    obtain_dep ⟨z, R, zr, vz⟩ := b.1 v Q vq
    exact ⟨z, R, zr, go tv vz⟩
  · intro z R zr
    obtain_dep ⟨v, Q, vq, vz, rq⟩ := b.2 z R zr
    obtain_dep ⟨t, P, tp, tv, qp⟩ := a.2 v Q vq
    exact ⟨t, P, tp, go tv vz, go rq qp⟩

theorem run_of_choices (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (pickLabel : ∀ i, M.mem i ω → ∀ L, Front_d pairs ω A N L →
      ∀ w, BranchAt_d pairs ω L w → ∃ y, Choose_d pairs ω A T N J i L w y)
    (hp : M.mem p A) (pn : M.mem p N) :
    ∃ X H, Run pairs ω A T N J X H p := by
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs S A
  obtain_dep ⟨B, power⟩ := ZF.exists_powerSet zf W
  let η := (((Definable.nilEnv ω).push ω).push A).push N
  let ψ : UnarySchema 3 := {
    code := closedₛ front_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨X, set⟩ := ZF.separation_exists_d zf ψ η B
  have valid L : M.mem L X ↔ M.MemberSubset L W ∧ Front_d pairs ω A N L :=
    (set L).trans (and_congr (power L) (readₛ front_sat_l pairs Z.1 (η.push L)
      (.bound 3) (.bound 2) (.bound 1) .newest))
  have tree := (pos.2.1 p).mp hp
  obtain_dep ⟨o, ho, _⟩ := tree.2.1
  obtain_dep ⟨t, ht, _, split⟩ := tree.2.2 o ho
  obtain_dep ⟨d, pair⟩ := (pairs).total t p
  obtain_dep ⟨L₀, unit⟩ := KP.exists_singleton kp d
  have start u Q : Entry_d M u Q L₀ ↔ u = t ∧ Q = p := by
    constructor
    · rintro ⟨y, code, hy⟩
      have eq := (unit y).mp hy
      subst y
      exact kpair_injective_l M code pair
    · rintro ⟨rfl, rfl⟩
      exact ⟨d, pair, (unit d).mpr rfl⟩
  have base : M.mem L₀ X := by
    refine (valid L₀).mpr ⟨?_, ?_, ?_⟩
    · intro y hy
      have eq := (unit y).mp hy
      subst y
      exact (prod d).mpr ⟨t, tree.1.1 t ht, p, hp, pair⟩
    · intro u Q e
      obtain ⟨rfl, rfl⟩ := (start u Q).mp e
      exact ⟨hp, pn, ht, split⟩
    · intro u Q v R e e' _
      obtain ⟨a, b⟩ := (start u Q).mp e
      obtain ⟨c, d'⟩ := (start v R).mp e'
      exact ⟨a.trans c.symm, b.trans d'.symm⟩
  let ρ := ((((Definable.nilEnv ω).push ω).push A).push T).push J
  let φ : UnarySchema (4+2) := {
    code := closedₛ advance_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i L K : φ.denote ((ρ.push i).push L) K ↔ Advance_d pairs ω A T J i L K :=
    readₛ advance_sat_l pairs Z.1 (((ρ.push i).push L).push K)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨H, fn, initial, steps⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw base (by
    intro i L hi hl
    obtain_dep ⟨K, sub, good, step⟩ := advance_of_choices Z hw pos ((valid L).mp hl).2 i
      (pickLabel i hi L ((valid L).mp hl).2) prod
    exact ⟨K, (valid K).mpr ⟨sub, good⟩, (read i L K).mpr step⟩)
  have step i j L K ij il jk := (read i L K).mp (steps i j L K ij il jk)
  let χ : BinarySchema 0 := { code := closedₛ refines_m (.bound 1) .newest }
  have rel L K : χ.denote (Definable.nilEnv ω) L K ↔ Refines_d M L K :=
    readₛ refines_sat_l M Z.1 (((Definable.nilEnv ω).push L).push K) (.bound 1) .newest
  have chain := ZF.rel_chain_l pairs zf χ (Definable.nilEnv ω) hw fn
    (fun a b c _ _ _ h g => (rel a c).mpr (refine_trans ((rel a b).mp h) ((rel b c).mp g)))
    (fun i j L K ij il jk => (rel L K).mpr (refine_step Z hw (step i j L K ij il jk)))
  exact ⟨X, H, fn, fun _ L il => ((valid L).mp (fn.output_mem_of_pairMember il)).2,
    fun e he => ⟨L₀, t, initial e he, start⟩, step,
    fun i j L K ij il jk => (rel L K).mp (chain i j L K ij il jk)⟩

theorem run_exists (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (closed : Closed (M := M) A S N) (inj : M.IsSetInjectionFromTo pairs J N ω)
    (hp : M.mem p A) (pn : M.mem p N) :
    ∃ X H, Run pairs ω A T N J X H p := by
  exact run_of_choices Z hw pos
    (fun i _ _ front _ branch => branch_choice Z hw pos closed inj front i branch) hp pn

end Miller

end InfinitaryCombinatorics.CountableSupport
