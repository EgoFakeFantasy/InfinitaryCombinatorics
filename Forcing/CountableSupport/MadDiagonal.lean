import MadPositive

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mad

open Miller

variable (M : Structure.{u}) in
set_predicate Early_d / early_m (e k a) in M :=
  ⟪∃ i ∈ k, entry_sat_l(a, i, e)⟫

variable (M : Structure.{u}) in
set_predicate FarPoint_d / farPoint_m (C e R J k m) in M :=
  ⟪(∀ a ∈ C, early_sat_l(e, k, a) → ¬ m ∈ a) ∧
    ∀ j i, index_sat_l(J, j, i, k) → i ∈ m ∧ entry_sat_l(j, m, R)⟫

variable {w A C e R J : M.Domain}

private theorem early_bound (inj : M.IsSetInjectionFromTo pairs e C w) (k : M.Domain) :
    ∃ L, M.CardinalLessOrEqual pairs L k ∧ ∀ a, M.mem a L ↔ M.mem a C ∧ Early_d M e k a := by
  let η := ((Definable.nilEnv w).push e).push k
  let φ : UnarySchema 2 := { code := closedₛ early_m (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨L, cut⟩ := ZF.separation_exists_d zf φ η C
  have mem a : M.mem a L ↔ M.mem a C ∧ Early_d M e k a :=
    (cut a).trans (and_congr Iff.rfl (readₛ early_sat_l M Z.1 (η.push a) (.bound 2) (.bound 1) .newest))
  obtain_dep ⟨f, hf⟩ := ZF.exists_restriction zf pairs e L
  have fn := hf.isSetFunctionFromTo inj.1 (fun a ha => ((mem a).mp ha).1)
  refine ⟨L, ⟨f, ⟨fn.1, fn.2.1, ?_⟩, ?_⟩, mem⟩
  · intro a ha
    obtain_dep ⟨i, ik, ai⟩ := ((mem a).mp ha).2
    exact ⟨i, ik, (hf.2 a i).mpr ⟨ha, ai⟩⟩
  intro a b i ai bi
  exact inj.2 a b i ((hf.2 a i).mp ai).2 ((hf.2 b i).mp bi).2

private theorem far_points (positive : PositiveRows_d pairs w A R)
    (sub : M.MemberSubset C A) (inj : M.IsSetInjectionFromTo pairs e C w) (sch : Schedule M w J) :
    ∃ f, M.IsSetFunctionFromTo pairs f w w ∧ ∀ k m, Entry_d M k m f → FarPoint_d M C e R J k m := by
  let η := ((((Definable.nilEnv w).push C).push e).push R).push J
  let φ : BinarySchema 4 := {
    code := closedₛ farPoint_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read k m : φ.denote η k m ↔ FarPoint_d M C e R J k m :=
    readₛ farPoint_sat_l M Z.1 ((η.push k).push m)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := w) (Y := w) (by
    intro k hk
    obtain_dep ⟨L, size, mem⟩ := early_bound Z inj k
    have incl : M.MemberSubset L A := fun a ha => sub a ((mem a).mp ha).1
    by_cases used : ∃ j i, Index_d M J j i k
    · obtain_dep ⟨j, i, ji⟩ := used
      obtain ⟨hj, hi, uniq⟩ := sch.2 j i k ji
      obtain_dep ⟨m, hm, im, jm, out⟩ := positive j hj i hi k hk L incl size
      refine ⟨m, hm, (read k m).mpr ⟨fun a ha h => out a ((mem a).mpr ⟨ha, h⟩),
        fun x y xy => ?_⟩⟩
      obtain ⟨rfl, rfl⟩ := uniq x y xy
      exact ⟨im, jm⟩
    obtain_dep ⟨m, hm, _, _, out⟩ := positive k hk k hk k hk L incl size
    exact ⟨m, hm, (read k m).mpr ⟨fun a ha h => out a ((mem a).mpr ⟨ha, h⟩),
      fun j i ji => (used ⟨j, i, ji⟩).elim⟩⟩)
  exact ⟨f, fn, fun k m km => (read k m).mp (pick k m km)⟩

/-- Simultaneously meet the positive rows and avoid a given countable
part of the family. No cofinality of the scheduled indices is presumed:
bound the image of the entire initial segment before a forbidden slot. -/
theorem diagonal (hw : M.IsOmega w) (positive : PositiveRows_d pairs w A R)
    (sub : M.MemberSubset C A) (small : M.CardinalLessOrEqual pairs C w) :
    ∃ X, InfiniteReal_d M w X ∧ HitsRows_d M w R X ∧ ∀ a, M.mem a C → ¬ MeetsInf_d M w X a := by
  obtain_dep ⟨J, sch⟩ := schedule Z hw
  obtain_dep ⟨e, inj⟩ := small
  obtain_dep ⟨f, fn, pick⟩ := far_points Z positive sub inj sch
  obtain_dep ⟨X, ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have subX : M.MemberSubset X w := by
    intro m hm
    obtain_dep ⟨k, km⟩ := (ran m).mp hm
    exact fn.output_mem_of_pairMember km
  have hits : HitsRows_d M w R X := by
    intro j hj i hi
    obtain_dep ⟨k, hk, code⟩ := sch.1 j i hj hi
    obtain_dep ⟨m, hm, km⟩ := fn.2.2 k hk
    have ip := (pick k m km).2 j i code
    exact ⟨m, hm, ip.1, (ran m).mpr ⟨k, km⟩, ip.2⟩
  refine ⟨X, ⟨subX, fun i hi => ?_⟩, hits, fun a ha hit => ?_⟩
  · obtain_dep ⟨m, _, im, mx, _⟩ := hits i hi i hi
    exact ⟨m, mx, im⟩
  obtain_dep ⟨i, hi, ai⟩ := inj.1.2.2 a ha
  obtain_dep ⟨b, hb, init⟩ := ZF.omega_prefix_bound_l zf hw fn hi
  obtain_dep ⟨m, mx, ma, bm⟩ := hit b hb
  obtain_dep ⟨k, km⟩ := (ran m).mp mx
  have ord := hw.isOrdinal kp
  have no (ki : M.mem k i ∨ k = i) : False :=
    KP.mem_irrefl_d kp m ((ord.mem (subX m mx)).transitive b bm m (init k m ki km))
  rcases ord.wellOrder.linear.compare k (fn.input_mem_of_pairMember km) i hi with eq | ki | ik
  · exact no (Or.inr (Z.1.eq_of_same_members k i eq))
  · exact no (Or.inl ki)
  exact (pick k m km).1 a ha ⟨i, ik, ai⟩ ma

end Mad

end InfinitaryCombinatorics.CountableSupport
