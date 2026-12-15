import InfinitaryCombinatorics.PCF.PanelFubiniExchange

/-!
# Live pure addresses after deletion of finitely many low generators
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
/-- Actual labels, retaining the original address and the original cut law. -/
def cleanLayer (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u})
    (F : Set Cardinal.{u}) (n : ℕ) : Set (Point δ) :=
  {x | (x,n+1) ∈ B τ ∧ (∀ ν ∈ F, (x,n+1) ∉ B ν) ∧
    finStep (k x) (n+1) < τ ∧
    AtTail (pairedRow k (fun _ => n)) R i (finStep (k x) (n+1))}

def LayerWidth (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u})
    (F : Set Cardinal.{u}) (Z : Set ℕ) (N : ℕ) : Prop :=
  ∀ n ∈ Z, ∃ z : Fin N → Cardinal.{u},
    ∀ x ∈ cleanLayer k B R i τ F n, finStep (k x) (n+1) ∈ range z

theorem ThinPureRows.bound_layers (h : ThinPureRows k R i τ)
    (B : Cardinal.{u} → Set (Point δ × ℕ)) :
    ∃ N Z, IsCofinal Z ∧ LayerWidth k B R i τ ∅ Z N := by
  obtain ⟨N,Z,hZ,hz⟩ := h
  refine ⟨N,Z,hZ,?_⟩
  intro n hn
  obtain ⟨z,hz⟩ := hz n hn
  exact ⟨z,fun _ hx => hz _ hx.2.2.1 hx.2.2.2⟩

end InfinitaryCombinatorics.PCF
