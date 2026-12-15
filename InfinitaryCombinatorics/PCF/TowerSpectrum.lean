import InfinitaryCombinatorics.PCF.TowerSupportCut

/-!
# The bounded spectrum on an arbitrary subfamily is exactly its order closure
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
theorem RecurrentPrefixTower.tail (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (hS : S ⊆ T) (hc : CutLaw S i U) :
    HasTrueCofinality (frame b U) (length (b i)) := by
  have hi := strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed
    (strictLimitPoints_mono hS hc.strict_limit)
  exact h.table.every_tail hk hp hG hq (h.active hi) (hc.enlarge (hS.trans h.active))

/-- Every below-μ law is classified on its original support; conversely
even the non-principal labels are realised on the prescribed support. -/
theorem RecurrentPrefixTower.spectrum (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (hg : Monotone k) (he : ∀ ξ < μ, ∃ i, ξ < k i) (hS : S ⊆ T) (hl : τ < μ) :
    OnSupport b S τ ↔ τ ∈ b '' (S ∪ StrictLimitPoints S) := by
  constructor
  · rintro ⟨U,hu,hs,ht⟩
    rcases h.law_cut hk hp hg he hS hu ((hu.small_or_compl_small _).resolve_left hs)
      ht hl with ⟨i,hi,_,heq⟩|⟨i,hi,hc⟩
    · exact ⟨i,Or.inl hi,heq⟩
    exact ⟨i,Or.inr hi,unique_tcf _ (h.tail hk hp hG hq hS hc) ht⟩
  rintro ⟨i,hi,rfl⟩
  rcases hi with hi|hi
  · exact ⟨_,Ideal.excludePoint_isUltrafilterDual i,fun hs => hs hi,
      principal_tcf b (fun j => (h.table.progressive hk hp j).1) i⟩
  obtain ⟨U,hc⟩ := prefix_cut_exists hi
  exact ⟨U,hc.ultra,fun hs => (hc.ultra.small_iff_not_eventually _).mp hs
    (U.eventually_mono hc.sites fun _ hj => hj.1),h.tail hk hp hG hq hS hc⟩

/-- A below-μ value at a specified level leaves no freedom for the
location of its witnessing law. -/
theorem RecurrentPrefixTower.resolve_law (h : RecurrentPrefixTower k μ G E Q T V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (hg : Monotone k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hS : S ⊆ T) (hi : i ∈ T) (hu : U.IsUltrafilterDual) (hs : U.Eventually S) :
    HasTrueCofinality (frame b U) (length (b i)) ↔
      U = Ideal.excludePoint i ∨ CutLaw S i U := by
  constructor
  · intro ht
    rcases h.law_cut hk hp hg he hS hu hs ht (h.table.active i (h.active hi)).below with
        ⟨j,hj,heq,hb⟩|⟨j,hj,hc⟩
    · exact Or.inl ((h.strict.injOn (hS hj) hi hb) ▸ heq)
    have hj' := strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed
      (strictLimitPoints_mono hS hj)
    have heq := h.strict.injOn hj' hi (unique_tcf _ (h.tail hk hp hG hq hS hc) ht)
    exact Or.inr (heq ▸ hc)
  rintro (rfl|hc)
  · exact principal_tcf b (fun j => (h.table.progressive hk hp j).1) i
  exact h.tail hk hp hG hq hS hc

end InfinitaryCombinatorics.PCF
