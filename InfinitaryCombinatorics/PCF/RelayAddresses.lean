import InfinitaryCombinatorics.PCF.GapReadings

/-!
# Turn every low inner positive reading back into a genuine original address
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}
  {L : ℕ → Point δ → Cardinal.{u}} {g : ℕ → Point δ → Point δ}
  {T : Set (Point δ)} {e f : ℕ → Point δ}
  {n a R : ℕ} {c b z : ℕ → Cardinal.{u}} {t : Point δ}

/-- On overflow use y merely as a location. The address identity is
required only for readings below μ. It will hold on a whole tail once
the actual sum has a low value. -/
structure RelayAddresses (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (y : Point δ → Point δ) (L : ℕ → Point δ → Cardinal.{u})
    (g : ℕ → Point δ → Point δ) : Prop where
  right : ∀ n j, y j ≤ g n j
  exact_at : ∀ n j, j ∈ E → L (n+1) j < μ →
    horizontalRow k (n+1) (g n j) = L (n+1) j ∧
      (j,n+1) ∈ G (horizontalRow k (n+1) (g n j))

theorem GapReadings.addresses (p : GapReadings k μ G E y V L)
    (w : OrderedGap k μ G C E d y q V) (hg : StrictMono k) :
    ∃ g, RelayAddresses k μ G E y L g := by
  classical
  have hex (n j) : ∃ s, y j ≤ s ∧ (j ∈ E → L (n+1) j < μ →
      horizontalRow k (n+1) s = L (n+1) j) := by
    by_cases h : j ∈ E ∧ L (n+1) j < μ
    · have hU := (w.active _ h.1).1
      obtain ⟨s,hs⟩ := w.trace.rows n _ h.2 ⟨V j,w.ultra j,fun hn =>
        ((w.ultra j).small_iff_not_eventually _).mp hn
          ((V j).eventually_mono hU.sites fun _ ht => ht.1),p.value (n+1) j⟩
      have hy := w.trace.singular _ (w.owners (w.next j).1)
      refine ⟨s,le_of_not_gt fun hs' => ?_,fun _ _ => hs⟩
      exact (finStep_lt (hg hs') hy (n+1)).not_ge ((p.above _ _ h.1).le.trans_eq hs.symm)
    exact ⟨y j,le_rfl,fun hj hl => (h ⟨hj,hl⟩).elim⟩
  choose g hright hval using hex
  refine ⟨g,hright,?_⟩
  intro n j hj hl
  have he := hval n j hj hl
  exact ⟨he,he.symm ▸ p.hit _ _ hj hl⟩

end InfinitaryCombinatorics.PCF
