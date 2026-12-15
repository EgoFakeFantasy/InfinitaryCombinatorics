import InfinitaryCombinatorics.PCF.PrefixCutProduct

/-!
# Closing active sites at all limit cuts, including named terminal readings
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
theorem RelayTable.limit_mem (h : RelayTable k μ G E Q V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hs : Q ⊆ E)
    (hR : Q ⊆ R) (htest : TestsDefects k μ G R)
    (hco : IsCofinal (relaySites k μ G E Q))
    (hi : i ∈ StrictLimitPoints (relaySites k μ G E Q)) :
    i ∈ relaySites k μ G E Q := by
  obtain ⟨W,hW⟩ := prefix_cut_exists hi
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (fun j => (h.progressive hk hp j).1) hW.ultra
  obtain ⟨he,hl⟩ := h.recover hk hp hG hW ht
  have hcut := h.join hW
  obtain ⟨j,hj,hij⟩ := hco i
  have hj' := h.active j hj
  have hb : τ < μ := by
    have hs' := (hcut.enlarge hs).on_prefix he
    exact ((hj'.top hk hp hG hs).2 _ (hs'.mono
      (fun _ hl => ⟨hl.1,lt_of_lt_of_le hl.2 hij⟩))).trans_lt hj'.below
  refine ⟨_,τ,hcut,hb,he,hl,?_⟩
  by_cases hn : τ ∈ range (horizontalRow k 0)
  · exact hG.tests_terminal hn
  exact htest i _ τ (hcut.enlarge hR) ⟨hb,hn,he⟩

/-- All active labels are nested along their actual order, including
those which are not coordinates of the initial terminal row. -/
theorem RelayTable.nested (h : RelayTable k μ G E Q V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hs : Q ⊆ E) (hi : i ∈ relaySites k μ G E Q)
    (hj : j ∈ relaySites k μ G E Q) (hji : j ≤ i) : G (b j) ⊆ G (b i) := by
  have hj' := h.active j hj
  have hi' := h.active i hi
  apply hj'.test
  exact terminal_tcf_support hk hp hj'.cut.ultra hj'.value
    ((V j).eventually_mono hj'.cut.sites
      (fun t ht => hi'.cover t (hs ht.1) (lt_of_lt_of_le ht.2 hji)))

end InfinitaryCombinatorics.PCF
