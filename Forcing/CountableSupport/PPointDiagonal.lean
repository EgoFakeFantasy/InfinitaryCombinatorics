import CountableTower

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace PPoint

/- Blass–Shelah, Simple P-points and the Rudin–Keisler ordering,
§4. The tail starts at n itself, as required by the prefix of length n. -/
variable (M : Structure.{u}) in
set_predicate Diagonal_d / diagonal_m (ω D F Y) in M :=
  ⟪Y ∈ D ∧ ∀ i ∈ ω, ∃ n ∈ ω, i ∈ n ∧ ∀ X ∈ D,
    entry_sat_l(n, X, F) → ∀ z ∈ Y, ¬ z ∈ n → z ∈ X⟫

variable (M : Structure.{u}) in
set_predicate Cutoff_d / cutoff_m (ω F B i a) in M :=
  ⟪∀ n ∈ ω, Formula.satisfies_isSuccessor_iff(n, i) →
    ∀ X, entry_sat_l(n, X, F) → ∀ z ∈ B, a ∈ z → z ∈ X⟫

variable {ω D F : M.Domain}

/-- Lemma 4.4 for an arbitrary P-point base. First pseudointersect the
range, then leave gaps at cofinally many cutoffs for the shifted list. -/
theorem diagonal (hw : M.IsOmega ω) (base : PBase_d pairs ω D)
    (seq : M.IsSetFunctionFromTo pairs F ω D) :
    ∃ Y, Diagonal_d M ω D F Y := by
  obtain_dep ⟨L, ran⟩ := ZF.exists_range_of_setFunction zf pairs seq.1 seq.2.1
  have size := small_range Z (hw.isOrdinal kp)
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h)) seq.1 seq.2.1 ran
  have sub : M.MemberSubset L D := fun X hx =>
    ((ran X).mp hx).elim (fun _ ix => seq.output_mem_of_pairMember ix)
  obtain_dep ⟨B, bd, tails⟩ := base.2.2.2 L sub size
  let η := (((Definable.nilEnv B).push ω).push F).push B
  let φ : BinarySchema 3 := {
    code := closedₛ cutoff_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i a : φ.denote η i a ↔ Cutoff_d M ω F B i a :=
    readₛ cutoff_sat_l M Z.1 ((η.push i).push a) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := ω) (Y := ω) (by
    intro i hi
    obtain_dep ⟨n, succ, hn⟩ := hw.1.2 i hi
    obtain_dep ⟨X, _, nx⟩ := seq.2.2 n hn
    obtain_dep ⟨a, ha, tail⟩ := tails X ((ran X).mpr ⟨n, nx⟩)
    refine ⟨a, ha, (law i a).mpr ?_⟩
    intro m _ next V mv
    have eq := Z.1.eq_of_same_members m n (fun z => (next z).trans (succ z).symm)
    subst m
    exact seq.1.2 n X V nx mv ▸ tail)
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  obtain_dep ⟨Y, yd, yb, _, gaps⟩ := (PBase_d.reservoir Z hw base).gaps B bd o ho f fn
  refine ⟨Y, yd, fun b hb => ?_⟩
  obtain_dep ⟨i, hi, bi, gap⟩ := gaps b hb
  obtain_dep ⟨n, succ, hn⟩ := hw.1.2 i hi
  obtain_dep ⟨a, _, ia⟩ := fn.2.2 i hi
  refine ⟨n, hn, (succ b).mpr (Or.inl bi), fun X _ nx z zy zn => ?_⟩
  have iz : M.mem i z := by
    rcases (hw.isOrdinal kp).wellOrder.linear.compare z ((base.1 Y yd).1 z zy) i hi with eq | zi | iz
    · exact (zn ((succ z).mpr (Or.inr eq))).elim
    · exact (zn ((succ z).mpr (Or.inl zi))).elim
    exact iz
  exact (law i a).mp (pick i a ia) n hn succ X nx z (yb z zy) (gap z zy iz a ia)

include Z in
/-- One lower bound works for all diagonal witnesses it refines
modulo finite, even when the lists themselves are new. -/
theorem diagonal_tail {B Y} (hw : M.IsOmega ω) (big : InfiniteReal_d M ω B)
    (bd : M.mem B D) (tail : TailSub_d M ω B Y) (diag : Diagonal_d M ω D F Y) :
    Diagonal_d M ω D F B := by
  obtain_dep ⟨a, ha, sub⟩ := tail
  refine ⟨bd, fun i hi => ?_⟩
  obtain_dep ⟨k, hk, ak, ik⟩ := above_two Z hw ha hi
  obtain_dep ⟨n, hn, kn, good⟩ := diag.2 k hk
  have tr := ((hw.isOrdinal kp).mem hn).transitive k kn
  refine ⟨n, hn, tr i ik, fun X xd nx z zb zn => good X xd nx z (sub z zb ?_) zn⟩
  rcases (hw.isOrdinal kp).wellOrder.linear.compare z (big.1 z zb) a ha with eq | za | az
  · exact (zn ((Z.1.eq_of_same_members z a eq).symm ▸ tr a ak)).elim
  · exact (zn (((hw.isOrdinal kp).mem hn).transitive a (tr a ak) z za)).elim
  exact az

end PPoint

end InfinitaryCombinatorics.CountableSupport
