import InfinitaryCombinatorics.PCF.NestedTraceCrossing

/-!
# The first original address after an entire omega block, without replacing the receiver
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}
structure FirstBlockExit (k : Point δ → Cardinal.{u}) (i j : Point δ) : Prop where
  exits : omegaStep (k i) ≤ k j
  least : ∀ t, omegaStep (k i) ≤ k t → j ≤ t

theorem firstBlockExit_exists
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hi : omegaStep (k i) < μ) :
    ∃ j, FirstBlockExit k i j := by
  let S := {t | omegaStep (k i) ≤ k t}
  obtain ⟨t,ht⟩ := he _ hi
  have hn : S.Nonempty := ⟨t,ht.le⟩
  exact ⟨wellFounded_lt.min S hn,wellFounded_lt.min_mem S hn,
    fun _ hl => wellFounded_lt.min_le (show _ ∈ S from hl)⟩

theorem FirstBlockExit.above (w : FirstBlockExit k i j) (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (v : U.IsUltrafilterDual) (he : U.Eventually E)
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) U) (length τ))
    (hh : finStep (omegaStep (k i)) (n+1) ≤ τ) :
    finStep (k j) (n+1) ≤ τ := by
  rcases lt_or_ge τ μ with hl|hl
  · obtain ⟨t,rfl⟩ := q.rows n τ hl
      ⟨U,v,fun hs => v.not_small_and_compl_small _ ⟨hs,he⟩,ht⟩
    have ht' : omegaStep (k i) ≤ k t := by
      by_contra! hy
      have hlo : finStep (k t) (n+1) < omegaStep (k i) :=
        finStep_lt hy (omegaStep_singular (h.aleph i)) _
      exact hlo.not_ge ((lt_finStep_succ _ n).le.trans hh)
    exact (finStep_strictMono_base _).monotone (h.strict.monotone (w.least t ht'))
  exact (finStep_lt (h.below j) h.singular _).le.trans hl

end InfinitaryCombinatorics.PCF
