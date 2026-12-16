import InfinitaryCombinatorics.PCF.StationRowLadder

/-!
# Countable cofinality suffices; the width of the given cut law is arbitrary
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

universe u₀
variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {J : Type u₀}

theorem CutLaw.prescribed_station (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) (hM : ∀ n, U.Eventually (M n))
    (v : ℕ → Point δ → ℕ) [Countable J] (W : J → Point δ → Prop)
    (hW : ∀ j, U.Eventually (W j)) :
    ∃ e c, StationRowLadder k X i M v e c ∧
      ∀ j, ((Ideal.finiteSet ℕ).pushforward e).Eventually (W j) := by
  obtain ⟨R,hR,he⟩ := Order.exists_cof_eq (Iio i)
  letI : Countable R := (le_aleph0_iff_set_countable.mp (he.trans hi).le).to_subtype
  let P : R ⊕ ℕ ⊕ J → Point δ → Prop :=
    Sum.elim (fun t l => t.val.val < l) (Sum.elim M W)
  have hp : LawPositive (fun K => ∀ y, K.Eventually (P y)) (X ∩ Iio i) := by
    refine ⟨U,hU.ultra,?_,hU.sites⟩
    rintro (t|m|j)
    · exact hU.finalSeg _ t.val.property
    · exact hM m
    exact hW j
  have ht (K : Ideal (Point δ)) (hw : ∀ y, K.Eventually (P y)) (l : Point δ) (hl : l < i) :
      K.Eventually fun x => l < x := by
    obtain ⟨t,ht,hle⟩ := hR ⟨l,hl⟩
    exact K.eventually_mono (hw (.inl ⟨t,ht⟩)) fun _ hx => lt_of_le_of_lt
      (show l ≤ t.val from hle) hx
  have hn : ∀ K : Ideal (Point δ), K.IsUltrafilterDual → K.Eventually (X ∩ Iio i : Set (Point δ)) →
      (∀ y, K.Eventually (P y)) → ∀ l, K ≠ Ideal.excludePoint l := by
    rintro _ _ hs hw l rfl
    have hl := (Ideal.excludePoint_eventually_iff l _).mp hs
    exact (lt_irrefl l) ((Ideal.excludePoint_eventually_iff l _).mp (ht _ hw l hl.2))
  obtain ⟨e,c,hm,he',hw,hc,hs⟩ := simultaneous_frechet_minima
    (a := fun n l => horizontalRow k (v n l) l) hp hn
    (fun n l => rowArray_regular h.aleph (l,v n l))
    (fun n l => (h.size l).trans (base_lt_horizontalRow k (v n l) l))
  exact ⟨e,c,⟨hm,he',ht _ hw,fun n => hw (.inr (.inl n)),hc,hs⟩,
    fun j => hw (.inr (.inr j))⟩

end InfinitaryCombinatorics.PCF
