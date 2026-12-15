import InfinitaryCombinatorics.PCF.KernelFixedRows

/-!
# Iterate a universal kernel without changing the fixed-row profile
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
/-- A finite number of transitions, not an alleged equality of laws. -/
def panelOrbit (V : Point δ → Ideal (Point δ)) (U : Ideal (Point δ)) :
    ℕ → Ideal (Point δ) :=
  Nat.rec U (fun _ W => W.fubini V)

structure KernelOrbit (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (U : Ideal (Point δ))
    (V : Point δ → Ideal (Point δ)) : Prop where
  law : ∀ m, SaturatedPanelLaw k μ B Y₀ i τ (panelOrbit V U m)
  tests : ∀ m, RejectedBy (PureQuery μ B) (panelOrbit V U m) = RejectedBy (PureQuery μ B) U
  fixed : ∀ m n, SameCappedValue k μ n U (panelOrbit V U m)
  exact_read : ∀ m n ν, ν < μ →
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) →
    ReadsRowValue k n ν (panelOrbit V U m) V

theorem UniversalAnchorKernel.orbit (h : UniversalAnchorKernel μ B Y₀ i V)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hB : JechSystem (rowArray k) B)
    (hr : Y₀ 0 ⊆ E) (htop : PrefixTop k E i τ)
    (hs : SaturatedPanelLaw k μ B Y₀ i τ U) :
    KernelOrbit k μ B Y₀ i τ U V := by
  have aux (m : ℕ) : SaturatedPanelLaw k μ B Y₀ i τ (panelOrbit V U m) ∧
      RejectedBy (PureQuery μ B) (panelOrbit V U m) = RejectedBy (PureQuery μ B) U := by
    induction m with
    | zero => exact ⟨hs,rfl⟩
    | succ m ih =>
      obtain ⟨hw,he⟩ := ih.1.transition h hk hp hB hr htop
      exact ⟨hw,he.trans ih.2⟩
  have hu (m) := ((aux m).1.cut 0).ultra
  have hf (m n) := all_capped_rows_of_rejections hk hp hB (hs.cut 0).ultra (hu m) (aux m).2 n
  refine ⟨fun m => (aux m).1,fun m => (aux m).2,hf,?_⟩
  intro m n ν hl ht
  have hstep : SameCappedValue k μ n (panelOrbit V U m) (panelOrbit V U m.succ) :=
    all_capped_rows_of_rejections hk hp hB (hu m) (hu m.succ)
      ((aux m.succ).2.trans (aux m).2.symm) n
  exact h.read_below hk hp (hu m) hl hstep ((hf m n).exact_below hk (hu m) ht hl)

end InfinitaryCombinatorics.PCF
