import InfinitaryCombinatorics.PCF.LawProfileChoice

/-!
# Exact defect values and tail laws pass to cluster laws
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
theorem LawCluster.defect {𝒜 : Set (Ideal (Point δ))}
    (h : LawCluster 𝒜 U) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (ht : ∀ W ∈ 𝒜, W.IsUltrafilterDual ∧ TerminalDefect k μ W τ) :
    TerminalDefect k μ U τ := by
  have hn : 𝒜.Nonempty := by
    by_contra hx
    exact h.ultra.1 (h.small _ fun W hw => (hx ⟨W,hw⟩).elim)
  obtain ⟨W,hw⟩ := hn
  refine ⟨(ht W hw).2.below,(ht W hw).2.missing,?_⟩
  obtain ⟨ρ,_,hv⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular hk (t,0)) h.ultra
  have hle := terminal_le_of_mem hk hp hB h.ultra hv
    (h.retain fun V hV => terminal_generator_large hk hp hB (ht V hV).1 (ht V hV).2.value)
  have hge : τ ≤ ρ := by
    by_contra! hn
    refine (h.ultra.small_iff_not_eventually _).mp ?_ (terminal_generator_large hk hp hB h.ultra hv)
    apply h.small
    intro V hV
    exact ((ht V hV).1.small_iff_not_eventually _).mpr
      (fun he => hn.not_ge (terminal_le_of_mem hk hp hB (ht V hV).1 (ht V hV).2.value he))
  exact le_antisymm hle hge ▸ hv

theorem LawCluster.cut {𝒜 : Set (Ideal (Point δ))} (h : LawCluster 𝒜 U)
    (hc : ∀ W ∈ 𝒜, CutLaw C i W) : CutLaw C i U :=
  ⟨h.ultra,h.retain (fun W hw => (hc W hw).sites),
    fun j hj => h.retain (fun W hw => (hc W hw).finalSeg j hj)⟩

end InfinitaryCombinatorics.PCF
