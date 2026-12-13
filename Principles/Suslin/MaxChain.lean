import Line

/-! Internal greedy maximal chain, adapted from YesMetaZFC
Model/Forcing/Stage/AntichainChoice.lean (Apache-2.0, see NOTICE-YesMetaZFC).
We test inclusion comparability and use the pool itself for a skipped item. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u


section
variable (M : Structure.{u})

set_predicate Inc[M] / inc_m (a b) in M := ⟪∀ x ∈ a, x ∈ b⟫

set_predicate ChainPick[M] / chainPick_m (D E F a) in M :=
  ⟪∃ i, (∀ j, j ∈ i ↔ (∃ q, entry_sat_l(j, q, F))) ∧ entry_sat_l(i, a, E) ∧
    ∀ j q, entry_sat_l(j, q, F) → q ∈ D → Inc(a, q) ∨ Inc(q, a)⟫

set_predicate ChainStep[M] / chainStep_m (D E F a) in M :=
  ⟪ChainPick(D, E, F, a) ∨ ((¬ (∃ q, ChainPick(D, E, F, q))) ∧
    Formula.satisfies_extensionalEq_iff_eq(a, D))⟫

set_predicate Chosen[M] / chosen_m (F a) in M :=
  ⟪∃ i, entry_sat_l(i, a, F)⟫

end

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left C) (KP.exists_pair K)
variable {ω κ X L F i j x y z A B U V : M.Domain}
include C

theorem maxChain (D : M.Domain) : ∃ A, M.MemberSubset A D ∧
    (∀ a, M.mem a A → ∀ b, M.mem b A → Inc M a b ∨ Inc M b a) ∧
    ∀ a, M.mem a D → (∀ b, M.mem b A → Inc M a b ∨ Inc M b a) → M.mem a A := by
  classical
  obtain_dep ⟨α, E, hα, fn, onto⟩ := ZFC.ordinal_enum_l C I D
  have unique {f a b} (ha : ChainPick M D E f a) (hb : ChainPick M D E f b) : a = b := by
    obtain_dep ⟨i, hi, ia, _⟩ := ha
    obtain_dep ⟨j, hj, jb, _⟩ := hb
    have eq := C.1.eq_of_same_members i j (fun k => (hi k).trans (hj k).symm)
    subst j
    exact fn.1.2 i a b ia jb
  let ρ : Env M 2 := ⟨fun i => [D,E].get i, fun _ => D⟩
  let φ : BinarySchema 2 := {
    code := closedₛ chainStep_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have sat f a : φ.denote ρ f a ↔ ChainStep M D E f a := readₛ chainStep_sat_l M C.1 ..
  have functional : M.IsClassFunctionOnTransfiniteSequences I (φ.denote ρ) := by
    intro f _
    by_cases has : ∃ a, ChainPick M D E f a
    · obtain ⟨a, ha⟩ := has
      exact ⟨a, (sat f a).mpr (Or.inl ha), fun b hb => ((sat f b).mp hb).elim
        (fun p => unique p ha) (fun p => False.elim (p.1 ⟨a, ha⟩))⟩
    · exact ⟨D, (sat f D).mpr (Or.inr ⟨has, rfl⟩), fun b hb => ((sat f b).mp hb).elim
        (fun p => False.elim (has ⟨b, p⟩)) And.right⟩
  obtain_dep ⟨F, seq, rule⟩ := ZF.recursiveSequence_exists Z I ρ φ functional hα
  let σ : Env M 1 := ⟨fun i => [F].get i, fun _ => F⟩
  let ψ : UnarySchema 1 := {
    code := closedₛ chosen_m (.bound 1) .newest }
  obtain ⟨A, mem⟩ := ZF.separation_exists_d Z ψ σ D
  have ma a : M.mem a A ↔ M.mem a D ∧ Chosen M F a :=
    (mem a).trans (and_congr_right fun _ => readₛ chosen_sat_l M C.1 ..)
  have earlier {i j a b} (ia : Entry_d M i a F) (jb : Entry_d M j b F)
      (ad : M.mem a D) (bd : M.mem b D) (ij : M.mem i j) : Inc M b a ∨ Inc M a b := by
    obtain_dep ⟨f, cut, h⟩ := rule j ((seq.2.2 j).mpr ⟨b, jb⟩) b jb
    rcases (sat f b).mp h with ⟨_, _, _, comp⟩ | h
    · exact comp i a ((cut.2 i a).mpr ⟨ij, ia⟩) ad
    · exact False.elim (ne_of_mem C bd h.2)
  refine ⟨A, fun a ha => ((ma a).mp ha).1, ?_, ?_⟩
  · intro a ha b hb
    obtain_dep ⟨ad, i, ia⟩ := (ma a).mp ha
    obtain_dep ⟨bd, j, jb⟩ := (ma b).mp hb
    rcases hα.wellOrder.linear.compare i ((seq.2.2 i).mpr ⟨a, ia⟩) j
        ((seq.2.2 j).mpr ⟨b, jb⟩) with eq | ij | ji
    · have := C.1.eq_of_same_members i j eq
      subst j
      have := seq.2.1.2 i a b ia jb
      subst b
      exact Or.inl (fun _ h => h)
    · exact (earlier ia jb ad bd ij).symm
    · exact earlier jb ia bd ad ji
  intro q hq comp
  obtain_dep ⟨i, hi, iq⟩ := onto q hq
  obtain ⟨a, ia⟩ := (seq.2.2 i).mp hi
  obtain_dep ⟨f, cut, h⟩ := rule i hi a ia
  have ready : ChainPick M D E f q :=
    ⟨i, (seq.restriction hi cut).2.2, iq, fun j r jr rd =>
      comp r ((ma r).mpr ⟨rd, j, ((cut.2 j r).mp jr).2⟩)⟩
  have eq : a = q := ((sat f a).mp h).elim (fun p => unique p ready)
    (fun p => False.elim (p.1 ⟨q, ready⟩))
  subst a
  exact (ma q).mpr ⟨hq, i, ia⟩

end InfinitaryCombinatorics.Suslin
