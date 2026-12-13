import Line
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

/-! Compare the interior version of ccc with families of actual open
intervals. Choice of endpoint pairs is a set function inside the model. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u


section
variable (M : Structure.{u})

set_predicate IntervalRow[M] / intervalRow_m (X L G a) in M :=
  ⟪∃ l ∈ X, ∃ r ∈ X, entry_sat_l(l, r, L) ∧
    ∀ z ∈ X, entry_sat_l(a, z, G) ↔ (entry_sat_l(l, z, L) ∧ entry_sat_l(z, r, L))⟫

set_predicate Ends[M] / ends_m (X L G a p) in M :=
  ⟪∃ l ∈ X, ∃ r ∈ X, kpair_sat_l(p, l, r) ∧ entry_sat_l(l, r, L) ∧
    ∀ z ∈ X, entry_sat_l(l, z, L) → entry_sat_l(z, r, L) → entry_sat_l(a, z, G)⟫

set_predicate Inside[M] / inside_m (L f a z) in M :=
  ⟪∃ p l r, entry_sat_l(a, p, f) ∧ kpair_sat_l(p, l, r) ∧
    entry_sat_l(l, z, L) ∧ entry_sat_l(z, r, L)⟫
end

section
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate IntervalCCC / intervalCCC_m[𝒞] (ω X L) in M using I :=
  ⟪∀ A G, (∀ a ∈ A, IntervalRow(X, L, G, a)) →
    (∀ a ∈ A, ∀ b ∈ A, ∀ z ∈ X, entry_sat_l(a, z, G) → entry_sat_l(b, z, G) →
      Formula.satisfies_extensionalEq_iff_eq(a, b)) → Formula.satisfies_cardinalLessOrEqual_iff(A, ω)⟫

set_predicate CCCEquiv / cccEquiv_m[𝒞] () bound in M using I :=
  ⟪∀ ω X L, LineCCC(ω, X, L) ↔ IntervalCCC(ω, X, L)⟫
end

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left C) (KP.exists_pair K)
variable {ω κ X L F i j x y z A B U V : M.Domain}


include C in
theorem interval_iff : LineCCC I ω X L ↔ IntervalCCC I ω X L := by
  constructor
  · intro cc A G rows
    refine cc A G (fun a ha => ?_)
    obtain_dep ⟨l, hl, r, hr, lr, h⟩ := rows a ha
    exact ⟨l, hl, r, hr, lr, fun z hz lz zr => (h z hz).mpr ⟨lz, zr⟩⟩
  intro cc A G rows disjoint
  obtain ⟨P, hp⟩ := ZF.exists_cartesianProduct Z I X X
  let ρ : Env M 3 := ⟨fun i => [X,L,G].get i, fun _ => X⟩
  let φ : BinarySchema 3 := {
    code := closedₛ ends_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  have sat a p : φ.denote ρ a p ↔ Ends M X L G a p := readₛ ends_sat_l M C.1 ..
  have total a (ha : M.mem a A) : ∃ p, M.mem p P ∧ φ.denote ρ a p := by
    obtain_dep ⟨l, hl, r, hr, lr, h⟩ := rows a ha
    obtain ⟨p, pair⟩ := I.total l r
    exact ⟨p, (hp p).mpr ⟨l, hl, r, hr, pair⟩,
      (sat a p).mpr ⟨l, hl, r, hr, pair, lr, h⟩⟩
  obtain_dep ⟨f, fn, spec⟩ := ZFC.uniformize_formula_l I C φ ρ total
  let σ : Env M 2 := ⟨fun i => [L,f].get i, fun _ => L⟩
  let ψ : BinarySchema 2 := {
    code := closedₛ inside_m (.bound 2) (.bound 3) (.bound 1) .newest }
  obtain ⟨W, hw⟩ := rowsOn C ψ σ A X
  have mem a (ha : M.mem a A) z (hz : M.mem z X) : Entry_d M a z W ↔ Inside M L f a z :=
    (hw a ha z hz).trans (by exact readₛ inside_sat_l M C.1 ..)
  have refineRow a (ha : M.mem a A) : IntervalRow M X L W a ∧
      ∀ z, M.mem z X → Entry_d M a z W → Entry_d M a z G := by
    obtain_dep ⟨p, _, ap⟩ := fn.2.2 a ha
    obtain_dep ⟨l, hl, r, hr, pair, lr, inc⟩ := (sat a p).mp (spec a p ap)
    have iff z (hz : M.mem z X) : Entry_d M a z W ↔ Entry_d M l z L ∧ Entry_d M z r L := by
      refine (mem a ha z hz).trans ⟨?_, fun h => ⟨p, l, r, ap, pair, h⟩⟩
      rintro ⟨q, b, d, aq, code, h⟩
      have eq := fn.1.2 a q p aq ap
      subst q
      obtain ⟨e, e'⟩ := I.injective code pair
      subst b
      subst d
      exact h
    exact ⟨⟨l, hl, r, hr, lr, iff⟩, fun z hz h =>
      inc z hz ((iff z hz).mp h).1 ((iff z hz).mp h).2⟩
  exact cc A W (fun a ha => (refineRow a ha).1) (fun a ha b hb z hz az bz =>
    disjoint a ha b hb z hz ((refineRow a ha).2 z hz az) ((refineRow b hb).2 z hz bz))

noncomputable def intervalEquivalence : Sentence :=
  ⟨cccEquiv_m kpair_convention_l, cccEquiv_m_freeClosed kpair_convention_l⟩

theorem interval_equivalence : Derives ZFC intervalEquivalence := by
  apply FirstOrderSemantics.complete_l
    (YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom ⟨Axioms.extensionality, .zf .extensionality, rfl⟩)
  intro N h f
  let J := kpair_interpretation_l N h.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l h)))
  exact (cccEquiv_sat_l J h.1 (⟨Fin.elim0, f⟩ : Env N 0)).mpr (fun _ _ _ => interval_iff h)

end InfinitaryCombinatorics.Suslin
