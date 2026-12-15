import InfinitaryCombinatorics.PCF.RowRecoverySchedule

/-!
# Exact named values strictly below the missing terminal label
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
structure FloorProfileWitness (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (Y₀ : ℕ → Set (Point δ))
    (d : ℕ) (i : Point δ) (τ : Cardinal.{u}) (U : Ideal (Point δ))
    (a : ℕ) (g : ℕ → Point δ) : Prop extends StablePanelLaw k μ B Y₀ i τ U where
  start : d ≤ a
  strict : ∀ n ≥ a, finStep (k (g n)) (n+1) < τ
  read : ∀ n ≥ a, HasTrueCofinality (frame (pairedRow k (fun _ => n)) U)
    (length (finStep (k (g n)) (n+1)))
  screens : ∀ N, ∃ m,
    FinitePanelScreen k μ B Y₀ i U τ (fun n => finStep (k (g n)) (n+1)) a N m

theorem StablePanelLaw.profile_witness (h : StablePanelLaw k μ B Y₀ i τ U)
    (hs : FloorPanelStack k μ B R d Y₀) (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E)
    (hk : ∀ t, ℵ₀ ≤ k t) (hp : ∀ t, #(Point δ) < k t)
    (hw : ∀ t, pseudopower (omegaStep (k t)) = Order.succ (omegaStep (k t)))
    (hB : JechSystem (rowArray k) B)
    (hr : ∀ n : ℕ, ∀ ν < μ, OnSupport (fun j => finStep (k j) (n+1)) R ν →
      ν ∈ range (fun j => finStep (k j) (n+1))) :
    ∃ a g, FloorProfileWitness k μ B Y₀ d i τ U a g := by
  classical
  have hu := (h.cut 0).enlarge (hs.support 0)
  have dom := hdm _ _ _ ((h.cut 0).enlarge (hs.sub 0)) h.defect
  obtain ⟨a,ha,he⟩ := fixed_rows_strict hk hp hB h.defect.below
    (fun t ht => dom.1 t (hRE ht)) hr d
  letI : Nonempty (Point δ) := ⟨i⟩
  choose! g hl hv using fun n hn => he n hn U hu
  exact ⟨a,g,h,ha,hl,hv,h.screen hs hdm hRE hk hp hw hB
    (q := fun n => finStep (k (g n)) (n+1)) hv (fun n hn => (hl n hn).trans h.defect.below)⟩

end InfinitaryCombinatorics.PCF
