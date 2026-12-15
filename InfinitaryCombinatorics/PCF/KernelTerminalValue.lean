import InfinitaryCombinatorics.PCF.KernelLimitLaw

/-!
# The terminal label is unchanged by the universal kernel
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
theorem UniversalAnchorKernel.keep_defect (h : UniversalAnchorKernel μ B Y₀ i V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hr : Y₀ 0 ⊆ E) (htop : PrefixTop k E i τ)
    (hu : CutLaw (Y₀ 1) i U) (ht : TerminalDefect k μ U τ) :
    TerminalDefect k μ (U.fubini V) τ := by
  have hl := h.join 0 hu
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hl.ultra
  have hle := htop.2 _ ((hl.enlarge hr).on_prefix hρ)
  have hge := terminal_le_of_mem hk hp hB hu.ultra ht.value
    (h.reflect hu (hle.trans_lt ht.below) (terminal_generator_large hk hp hB hl.ultra hρ))
  exact ⟨ht.below,ht.missing,le_antisymm hle hge ▸ hρ⟩

theorem UniversalAnchorKernel.rejections (h : UniversalAnchorKernel μ B Y₀ i V)
    (hu : CutLaw (Y₀ 1) i U) :
    RejectedBy (PureQuery μ B) U ⊆ RejectedBy (PureQuery μ B) (U.fubini V) := by
  have hw := (h.join 0 hu).ultra
  intro p hp'
  apply (hw.small_iff_not_eventually _).mpr
  intro he
  obtain ⟨hl,hj⟩ := (pure_query_iff hw).mp he
  exact (hu.ultra.small_iff_not_eventually _).mp hp'
    ((pure_query_iff hu.ultra).mpr ⟨hl,h.reflect hu hl hj⟩)

end InfinitaryCombinatorics.PCF
