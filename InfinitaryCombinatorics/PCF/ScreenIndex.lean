import InfinitaryCombinatorics.PCF.MenuGeneratorUnion

/-!
# Index finite low screens inside the universe of the original sites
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
  {N₀ : Point δ → ℕ} {F₀ : Finset Cardinal.{u}} {e : ℕ → ℕ}
  {X₀ : Type u} {A₀ : Set (Point δ × ℕ)} {t₀ : X₀ → Cardinal.{u}}
def screenUnion (B : Cardinal.{u} → Set (Point δ × ℕ)) (F₀ : Finset Cardinal.{u}) :
    Set (Point δ × ℕ) := {x | ∃ γ ∈ F₀, x ∈ B γ}

/-- Index by subsets of the actual row array, not by a larger universe of
arbitrary cardinals. Choose one finite generating list per index. -/
abbrev ScreenIndex (B : Cardinal.{u} → Set (Point δ × ℕ)) (τ : Cardinal.{u}) :=
  {S : Set (Point δ × ℕ) // ∃ F : Finset Cardinal.{u}, (∀ γ ∈ F, γ < τ) ∧ S = screenUnion B F}

noncomputable section

def ScreenIndex.labels (x : ScreenIndex B τ) := x.property.choose

theorem ScreenIndex.low (x : ScreenIndex B τ) : ∀ γ ∈ x.labels, γ < τ := x.property.choose_spec.1

theorem ScreenIndex.same (x : ScreenIndex B τ) : x.val = screenUnion B x.labels := x.property.choose_spec.2

def ScreenIndex.ofLabels (hf : ∀ γ ∈ F₀, γ < τ) : ScreenIndex B τ :=
  ⟨screenUnion B F₀,F₀,hf,rfl⟩

def ScreenIndex.cone (x : ScreenIndex B τ) : Set (ScreenIndex B τ) := {y | x.val ⊆ y.val}

theorem ScreenIndex.directed (x y : ScreenIndex B τ) : ∃ z : ScreenIndex B τ, z.cone ⊆ x.cone ∩ y.cone := by
  classical
  have hl : ∀ γ ∈ x.labels ∪ y.labels, γ < τ :=
    fun γ h => (Finset.mem_union.mp h).elim (x.low γ) (y.low γ)
  refine ⟨ScreenIndex.ofLabels (B := B) hl,?_⟩
  intro t ht
  constructor
  · intro a ha
    obtain ⟨γ,hγ,hg⟩ := (congrArg (fun S => a ∈ S) x.same).mp ha
    exact ht ⟨γ,Finset.mem_union_left _ hγ,hg⟩
  intro a ha
  obtain ⟨γ,hγ,hg⟩ := (congrArg (fun S => a ∈ S) y.same).mp ha
  exact ht ⟨γ,Finset.mem_union_right _ hγ,hg⟩

end

end InfinitaryCombinatorics.PCF
