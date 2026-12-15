import InfinitaryCombinatorics.PCF.DeepAnchorChoice

/-!
# A single anchor kernel for every incoming law at a cut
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
/-- The kernel V is fixed before the input law and level. No intersection
of countably many conull sets is asserted. -/
structure UniversalAnchorKernel (μ : Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (Y₀ : ℕ → Set (Point δ)) (i : Point δ) (V : Point δ → Ideal (Point δ)) : Prop where
  base : ∀ j, CutLaw (Y₀ 0) i (V j)
  anchored : ∀ l U, CutLaw (Y₀ (l+1)) i U →
    U.Eventually fun j => ReflectingSiteLaw μ B (Y₀ l) i j (V j)

theorem PanelStack.universal_kernel (h : PanelStack k μ B R Y₀)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw (Y₀ 0) i U) :
    ∃ V, UniversalAnchorKernel μ B Y₀ i V := by
  choose V hV ha using choose_reflecting_site h.anti hU μ B
  refine ⟨V,hV,?_⟩
  intro l W hW
  obtain ⟨Z,b,hz⟩ := h.step l i W hW
  exact W.eventually_mono (hz.reflecting_sites hk hw hB)
    (fun j hj => ha j l ⟨Z j,hj⟩)

end InfinitaryCombinatorics.PCF
