import StemIteration
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail

/-! Four finite support forcings. Localization and anti-localization
use width h(i)=i. At a localization stem of length n the reserve embeds
two disjoint copies of the promise set into n. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Stem
open YesMetaZFC.SetTheory.Descriptive

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate NatStem_d / natStem_m (ω s F) in M using I :=
  ⟪(∃ n ∈ ω, Formula.satisfies_isFunctionFromTo_iff(s,n,ω)) ∧
    finite_sat_l(ω,F) ∧ ∀ f ∈ F, Formula.satisfies_isFunctionFromTo_iff(f,ω,ω)⟫

set_predicate Slalom_d / slalom_m (ω s n) in M using I :=
  ⟪∃ Y, Formula.satisfies_isPowerSet_iff(Y,ω) ∧ Formula.satisfies_isFunctionFromTo_iff(s,n,Y) ∧
    ∀ i a, entry_sat_l(i,a,s) → Formula.satisfies_cardinalLessOrEqual_iff(a,i)⟫

set_predicate Room_d / room_m (n F) in M using I :=
  ⟪Formula.satisfies_isEmpty_iff(F) ∨ ∃ o i B D,
    Formula.satisfies_isEmpty_iff(o) ∧ Formula.satisfies_isSuccessor_iff(i,o) ∧
    Formula.satisfies_isSuccessor_iff(B,i) ∧ Formula.satisfies_isCartesianProduct_iff(D,B,F) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(D,n)⟫

set_predicate LocStem_d / locStem_m (ω s F) in M using I :=
  ⟪(∃ n ∈ ω, Slalom_d(ω,s,n) ∧ Room_d(n,F)) ∧
    finite_sat_l(ω,F) ∧ ∀ f ∈ F, Formula.satisfies_isFunctionFromTo_iff(f,ω,ω)⟫

set_predicate AntiStem_d / antiStem_m (ω s F) in M using I :=
  ⟪(∃ n ∈ ω, Formula.satisfies_isFunctionFromTo_iff(s,n,ω)) ∧
    finite_sat_l(ω,F) ∧ ∀ f ∈ F, Slalom_d(ω,f,ω)⟫

end

section
variable (M : Structure.{u})

set_predicate Dom_d / dom_m (ω x f) in M :=
  ⟪∀ i ∈ ω, ∀ a b, kpair_sat_l(x,i,a) → entry_sat_l(i,b,f) → b ⊆ a⟫

set_predicate Diff_d / diff_m (ω x f) in M :=
  ⟪∀ i ∈ ω, ∀ a b, kpair_sat_l(x,i,a) → entry_sat_l(i,b,f) → b ≠ a⟫

set_predicate Catch_d / catch_m (ω x f) in M :=
  ⟪∀ i ∈ ω, ∀ a b, kpair_sat_l(x,i,a) → entry_sat_l(i,b,f) → b ∈ a⟫

set_predicate Avoid_d / avoid_m (ω x f) in M :=
  ⟪∀ i ∈ ω, ∀ a b, kpair_sat_l(x,i,a) → entry_sat_l(i,b,f) → ¬ a ∈ b⟫
end

noncomputable def natStemTest : BinarySchema 1 :=
  { code := closedₛ natStem_m (.bound 2) (.bound 1) .newest }
noncomputable def locStemTest : BinarySchema 1 :=
  { code := closedₛ locStem_m (.bound 2) (.bound 1) .newest }
noncomputable def antiStemTest : BinarySchema 1 :=
  { code := closedₛ antiStem_m (.bound 2) (.bound 1) .newest }
noncomputable def domTest : BinarySchema 1 :=
  { code := closedₛ dom_m (.bound 2) (.bound 1) .newest }
noncomputable def diffTest : BinarySchema 1 :=
  { code := closedₛ diff_m (.bound 2) (.bound 1) .newest }
noncomputable def catchTest : BinarySchema 1 :=
  { code := closedₛ catch_m (.bound 2) (.bound 1) .newest }
noncomputable def avoidTest : BinarySchema 1 :=
  { code := closedₛ avoid_m (.bound 2) (.bound 1) .newest }

theoremₛ natStem_base : Base.{u} natStemTest := by
  intro N nz ω o hw empty
  have hz := ZFC.models_zf_l nz
  let I := kpair_interpretation_l N nz.1 (KP.exists_pair (ZF.modelsKP hz))
  obtain_dep ⟨v, ev, hv⟩ := hw.1.1
  have eq := nz.1.eq_of_same_members v o (fun x => iff_of_false (ev x) (empty x))
  subst v
  have read : natStemTest.denote (⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env N 1) o o ↔
      NatStem_d I ω o o := by
    unfold natStemTest
    exact readₛ natStem_sat_l I nz.1
      (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env N 1).push o).push o)
      (.bound 2) (.bound 1) .newest
  refine read.mpr ⟨⟨o, hv, ds_empty_fun_l I empty⟩, ZF.finite_empty_l I hz hw empty,
    fun f hf => (empty f hf).elim⟩

theoremₛ locStem_base : Base.{u} locStemTest := by
  intro N nz ω o hw empty
  have hz := ZFC.models_zf_l nz
  let I := kpair_interpretation_l N nz.1 (KP.exists_pair (ZF.modelsKP hz))
  obtain_dep ⟨v, ev, hv⟩ := hw.1.1
  have eq := nz.1.eq_of_same_members v o (fun x => iff_of_false (ev x) (empty x))
  subst v
  have read : locStemTest.denote (⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env N 1) o o ↔
      LocStem_d I ω o o := by
    unfold locStemTest
    exact readₛ locStem_sat_l I nz.1
      (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env N 1).push o).push o)
      (.bound 2) (.bound 1) .newest
  refine read.mpr ⟨⟨o, hv, ?_, Or.inl empty⟩, ZF.finite_empty_l I hz hw empty,
    fun f hf => (empty f hf).elim⟩
  obtainₛ Y, hy := ⟪𝒫(ω)⟫
  refine ⟨Y, hy, ds_empty_fun_l I empty, ?_⟩
  rintro _ _ ⟨p, _, hp⟩
  exact (empty p hp).elim

theoremₛ antiStem_base : Base.{u} antiStemTest := by
  intro N nz ω o hw empty
  have hz := ZFC.models_zf_l nz
  let I := kpair_interpretation_l N nz.1 (KP.exists_pair (ZF.modelsKP hz))
  obtain_dep ⟨v, ev, hv⟩ := hw.1.1
  have eq := nz.1.eq_of_same_members v o (fun x => iff_of_false (ev x) (empty x))
  subst v
  have read : antiStemTest.denote (⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env N 1) o o ↔
      AntiStem_d I ω o o := by
    unfold antiStemTest
    exact readₛ antiStem_sat_l I nz.1
      (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env N 1).push o).push o)
      (.bound 2) (.bound 1) .newest
  refine read.mpr ⟨⟨o, hv, ds_empty_fun_l I empty⟩, ZF.finite_empty_l I hz hw empty,
    fun f hf => (empty f hf).elim⟩

end Stem

namespace Hechler
noncomputable def formula := Stem.formula Stem.natStemTest Stem.domTest
theoremₛ ordered : Definable.Ordered.{u} formula := Stem.ordered _ _ Stem.natStem_base
end Hechler

namespace EventuallyDifferent
noncomputable def formula := Stem.formula Stem.natStemTest Stem.diffTest
theoremₛ ordered : Definable.Ordered.{u} formula := Stem.ordered _ _ Stem.natStem_base
end EventuallyDifferent

namespace Localization
noncomputable def formula := Stem.formula Stem.locStemTest Stem.catchTest
theoremₛ ordered : Definable.Ordered.{u} formula := Stem.ordered _ _ Stem.locStem_base
end Localization

namespace AntiLocalization
noncomputable def formula := Stem.formula Stem.antiStemTest Stem.avoidTest
theoremₛ ordered : Definable.Ordered.{u} formula := Stem.ordered _ _ Stem.antiStem_base
end AntiLocalization

end InfinitaryCombinatorics.CountableSupport
