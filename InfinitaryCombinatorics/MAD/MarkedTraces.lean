import InfinitaryCombinatorics.MAD.CantorCommon
import InfinitaryCombinatorics.MAD.SupportColors
import InfinitaryCombinatorics.Invariants.PseudoIntersection
import Mathlib.Order.Zorn

/-!
# Centered families of traces with arbitrary Polish marks

A maximal centered subfamily of a splitting family has no infinite
pseudointersection. Use an uncountable centered graph to obtain a
Cantor parametrization with real marks on all finite supports. The
common-coordinate lemma makes its first projection injective.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal TopologicalSpace Invariants

variable {S T : Set (Set ℕ)}

/-- A splitter of a pseudointersection would extend the centered family. -/
theorem centered_witness_of_splitting (split : R0.Splitting T) :
    ∃ S ⊆ T, PseudoWitness S := by
  classical
  let fam := {S | S ⊆ T ∧ R0.Centered S}
  have hub : ∀ c ⊆ fam, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ A ∈ fam, ∀ D ∈ c, D ⊆ A := by
    intro c hc chain ne
    refine ⟨⋃₀ c,⟨sUnion_subset fun _ mem => (hc mem).1,?_⟩,
      fun _ mem => subset_sUnion_of_mem mem⟩
    intro F sub fin hF
    obtain ⟨A,mem,incl⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion
      ne chain.directedOn fin sub
    exact (hc mem).2 F incl fin hF
  have empty : ∅ ∈ fam := by
    refine ⟨empty_subset _,fun F sub _ ne => ?_⟩
    obtain ⟨a,m⟩ := ne
    exact False.elim (sub m)
  obtain ⟨A,_,maximal⟩ := zorn_subset_nonempty fam hub ∅ empty
  refine ⟨A,maximal.1.1,maximal.1.2,?_⟩
  rintro ⟨p,hp,almost⟩
  obtain ⟨s,ms,hit,miss⟩ := split p hp
  have step : insert s A ∈ fam := by
    refine ⟨insert_subset ms maximal.1.1,?_⟩
    intro F sub fin _
    have prior : F \ {s} ⊆ A := by
      intro t ht
      exact (mem_insert_iff.mp (sub ht.1)).resolve_left ht.2
    have err : (⋃ t ∈ F \ {s}, p \ t).Finite :=
      fin.sdiff.biUnion fun t ht => almost t (prior ht)
    apply (hit.sdiff err).mono
    rintro i ⟨⟨a,b⟩,ok⟩
    refine mem_iInter₂.mpr fun t mt => ?_
    by_cases eq : t = s
    · exact eq.symm ▸ b
    by_contra out
    exact ok (mem_iUnion₂.mpr ⟨t,⟨mt,eq⟩,a,out⟩)
  exact miss (almost s (maximal.2 step (subset_insert s A) (mem_insert _ _)))

theorem uncountable_centered_of_splitting (split : R0.Splitting T) :
    ∃ S ⊆ T, R0.Centered S ∧ ¬ S.Countable := by
  obtain ⟨S,sub,cen,no⟩ := centered_witness_of_splitting split
  exact ⟨S,sub,cen,fun count => no (countable_centered_pseudo count cen)⟩

variable {K : Type} [TopologicalSpace K] [PolishSpace K]

/-- A single injective first projection containing a common infinite set,
with prescribed marks at all finite inputs. The marks need no regularity. -/
theorem marked_common_of_centered (cen : R0.Centered S) (many : ¬ S.Countable)
    (mark : S → K) :
    ∃ (D : Set ℕ) (φ : (ℕ → Bool) → ℕ → Bool) (ψ : (ℕ → Bool) → K),
      D.Infinite ∧ Continuous φ ∧ Function.Injective φ ∧ Continuous ψ ∧
      (∀ x, D ⊆ {n | φ x n = true}) ∧
      ∀ x ∈ FiniteOnes, ∃ t : S, {n | φ x n = true} = t.val ∧ ψ x = mark t := by
  classical
  let P := (ℕ → Bool) × K
  let := TopologicalSpace.upgradeIsCompletelyMetrizable P
  let point (t : S) : P := (fun n => decide (n ∈ t.val),mark t)
  have read (t : S) : {n | (point t).1 n = true} = t.val := by ext; simp [point]
  have big : ℵ₀ < #(range point) := by
    apply lt_of_not_ge
    intro sm
    apply many
    apply ((le_aleph0_iff_set_countable.mp sm).image
      (fun z : P => {n | z.1 n = true})).mono
    intro t mt
    exact ⟨_,mem_range_self ⟨t,mt⟩,read ⟨t,mt⟩⟩
  obtain ⟨B,hB,_,hb⟩ := exists_countable_basis P
  obtain ⟨R,sub,ne,h⟩ := exists_preperfect_subset_of_small_basis hb le_rfl hB.le_aleph0 big
  obtain ⟨d,hd,inj,into⟩ := SupportColors.tree h ne
  have rep (x) (hx : x ∈ FiniteOnes) : ∃ t, point t = d x := sub (into x hx)
  let q (x) := (d x).1
  have one : InjOn q FiniteOnes := by
    intro x hx y hy eq
    obtain ⟨s,hs⟩ := rep x hx
    obtain ⟨t,ht⟩ := rep y hy
    have same : (point s).1 = (point t).1 :=
      (congrArg Prod.fst hs).trans (eq.trans (congrArg Prod.fst ht).symm)
    have st : s = t := by
      apply Subtype.ext
      rw [← read s,← read t,same]
    exact inj (hs.symm.trans ((congrArg point st).trans ht))
  have mem (x) (hx : x ∈ FiniteOnes) : {n | q x n = true} ∈ S := by
    obtain ⟨t,ht⟩ := rep x hx
    change {n | (d x).1 n = true} ∈ S
    rw [← ht,read]
    exact t.property
  obtain ⟨D,g,inf,cont,one',fin,all⟩ := cantor_common hd.fst one cen mem
  refine ⟨D,q ∘ g,(fun x => (d (g x)).2),inf,hd.fst.comp cont,one',
    hd.snd.comp cont,all,?_⟩
  intro x hx
  obtain ⟨t,ht⟩ := rep (g x) ((fin x).mpr hx)
  exact ⟨t,by change {n | (d (g x)).1 n = true} = t.val; rw [← ht,read],
    congrArg Prod.snd ht.symm⟩

theorem marked_common_of_splitting (split : R0.Splitting T) (mark : T → K) :
    ∃ (D : Set ℕ) (φ : (ℕ → Bool) → ℕ → Bool) (ψ : (ℕ → Bool) → K),
      D.Infinite ∧ Continuous φ ∧ Function.Injective φ ∧ Continuous ψ ∧
      (∀ x, D ⊆ {n | φ x n = true}) ∧
      ∀ x ∈ FiniteOnes, ∃ t : T, {n | φ x n = true} = t.val ∧ ψ x = mark t := by
  obtain ⟨S,sub,cen,many⟩ := uncountable_centered_of_splitting split
  obtain ⟨D,φ,ψ,inf,cφ,inj,cψ,all,old⟩ :=
    marked_common_of_centered cen many (fun s => mark ⟨s.val,sub s.property⟩)
  refine ⟨D,φ,ψ,inf,cφ,inj,cψ,all,?_⟩
  intro x hx
  obtain ⟨s,hs,eq⟩ := old x hx
  exact ⟨⟨s.val,sub s.property⟩,hs,eq⟩

end InfinitaryCombinatorics.MADTheory
