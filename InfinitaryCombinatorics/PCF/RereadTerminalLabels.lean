import InfinitaryCombinatorics.PCF.CoherentCutSystem

/-!
# Every tail law on the active labels recovers a full prefix maximum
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
theorem RelayTable.recover (h : RelayTable k μ G E Q V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G)
    (hc : CutLaw (relaySites k μ G E Q) i U)
    (ht : HasTrueCofinality (frame b U) (length τ)) :
    HasTrueCofinality (frame (horizontalRow k 0) (U.fubini V)) (length τ) ∧
      ∀ l ∈ E, l < i → (l,0) ∈ G τ := by
  have he := fubini_tcf (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) (fun j => (hp j).trans (base_lt_horizontalRow k 0 j))
    V h.ultra h.value hc.ultra ht
  have ha := terminal_generator_large hk hp hG (h.join hc).ultra he
  have hx := (Ideal.fubini_eventually_iff U V _).mp ha
  refine ⟨he,?_⟩
  intro l hl hli
  by_contra hn
  apply hc.ultra.1.not_eventually_false
  apply U.eventually_mono (U.eventually_and (U.eventually_and hc.sites hx) (hc.finalSeg l hli))
  intro j hj
  have hj' := h.active j hj.1.1.1
  have hon := terminal_tcf_support (A₀ := G τ) hk hp (h.ultra j) (h.value j) hj.1.2
  exact hn (hj'.test τ hon (hj'.cover l hl hj.2))

theorem RelayTable.maximum (h : RelayTable k μ G E Q V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hs : Q ⊆ E)
    (hc : CutLaw (relaySites k μ G E Q) i U)
    (ht : HasTrueCofinality (frame b U) (length τ)) :
    PrefixTop k E i τ := by
  obtain ⟨he,hl⟩ := h.recover hk hp hG hc ht
  exact ((h.join hc).enlarge hs).prefix_top hk hp hG he hl

end InfinitaryCombinatorics.PCF
