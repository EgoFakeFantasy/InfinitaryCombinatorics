import Formalizations.UniversalNull.BirthQuotient
import Formalizations.UniversalNull.ReturnEvent

/-! Construct the complete map from the relative product using its
fixed rectangles. No density of all the recomputed random events is
required. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
variable {N : Type u} [CompleteBooleanAlgebra N]

theorem invariant_span {I : Type*} (k : I → N) (β : Dynamics N)
    (stable : ∀ i g, β.map g (k i) = k i)
    (dense : ∀ p : N, p ≠ ⊥ → (∀ g, β.map g p = p) → ∃ i, k i ≠ ⊥ ∧ k i ≤ p)
    (x : N) (hx : ∀ g, β.map g x = x) : spanned k x := by
  let y := ⨆ i, ⨆ _ : k i ≤ x, k i
  have bound : x ≤ y := by
    rw [← disjoint_compl_right_iff,disjoint_iff]
    by_contra n
    have fix (g) : β.map g (x ⊓ yᶜ) = x ⊓ yᶜ := by
      have eq : β.map g y = y := by
        unfold y
        simp only [_root_.map_iSup,stable]
      rw [InfHomClass.map_inf,map_compl',hx,eq]
    obtain ⟨i,ne,l⟩ := dense _ n fix
    have le : k i ≤ y := le_iSup₂_of_le i (l.trans inf_le_left) le_rfl
    exact ne (bot_unique ((le_inf le (l.trans inf_le_right)).trans inf_compl_eq_bot.le))
  exact ⟨fun _ h => h.1,fun z h => bound.trans (iSup₂_le fun i l => h ⟨l,i,rfl⟩)⟩

variable {D S W : Type u} [CompleteBooleanAlgebra D] [CompleteBooleanAlgebra S]
    [CompleteBooleanAlgebra W] {a : CompleteLatticeHom D S} {j : CompleteLatticeHom D W}
    (d : Columns a j) (l : CompleteLatticeHom S N) (r : CompleteLatticeHom W N)
    (β : Dynamics N)

theorem fixed_from_basis {B : Type u} [CompleteBooleanAlgebra B]
    (i₁ : CompleteLatticeHom S B) (i₂ : CompleteLatticeHom W B)
    (basis : ∀ p : B, p ≠ ⊥ → ∃ z t, i₁ z ⊓ i₂ t ≠ ⊥ ∧ i₁ z ⊓ i₂ t ≤ p)
    (fixL : ∀ g z, β.map g (l z) = l z) (fixR : ∀ g t, β.map g (r t) = r t)
    (matchZero : ∀ z t, l z ⊓ r t = ⊥ ↔ i₁ z ⊓ i₂ t = ⊥)
    (dense : ∀ p : N, p ≠ ⊥ → (∀ g, β.map g p = p) → ∃ z t, l z ⊓ r t ≠ ⊥ ∧ l z ⊓ r t ≤ p) :
    ∃ U : CompleteLatticeHom (B) N, Function.Injective U ∧
      (∀ z, U (i₁ z) = l z) ∧ (∀ t, U (i₂ t) = r t) ∧
      (∀ x, x ∈ range U ↔ ∀ g, β.map g x = x) := by
  let i := fun p : S × W => i₁ p.1 ⊓ i₂ p.2
  let k := fun p : S × W => l p.1 ⊓ r p.2
  have di : ∀ x, spanned i x := by
    apply span_of_dense
    intro p np
    obtain ⟨z,t,n,h⟩ := basis p np
    exact ⟨(z,t),n,h⟩
  have fk (p : S × W) g : β.map g (k p) = k p := by
    unfold k
    rw [InfHomClass.map_inf,fixL,fixR]
  have gen := invariant_span k β fk (by
    intro p np hp
    obtain ⟨z,t,n,h⟩ := dense p np hp
    exact ⟨(z,t),n,h⟩)
  have eq (p q : S × W) : Disjoint (k p) (k q) ↔ Disjoint (i p) (i q) := by
    rw [disjoint_iff,disjoint_iff]
    unfold i k
    rw [inf_inf_inf_comm (l _) (r _) (l _) (r _),
      inf_inf_inf_comm (i₁ _) (i₂ _) (i₁ _) (i₂ _)]
    simp only [← InfHomClass.map_inf,matchZero]
  obtain ⟨f,hf,s,ran⟩ := fixed_compare i k β.map di fk gen eq
  obtain ⟨U,u,_⟩ := fixed_column β.map β.one β.mul f s ran
  refine ⟨U,fun x y h => f.injective (by rwa [u,u] at h),?_,?_,?_⟩
  · intro z
    rw [u]
    simpa [i,k] using hf (z,⊤)
  · intro t
    rw [u]
    simpa [i,k] using hf (⊤,t)
  intro x
  rw [show ⇑U = ⇑f from funext u]
  exact ran x

theorem fixed_rectangle_column
    (fixL : ∀ g z, β.map g (l z) = l z) (fixR : ∀ g t, β.map g (r t) = r t)
    (matchZero : ∀ z t, l z ⊓ r t = ⊥ ↔ d.left z ⊓ d.right t = ⊥)
    (dense : ∀ p : N, p ≠ ⊥ → (∀ g, β.map g p = p) → ∃ z t, l z ⊓ r t ≠ ⊥ ∧ l z ⊓ r t ≤ p) :
    ∃ U : CompleteLatticeHom (ProductBA a j) N, Function.Injective U ∧
      (∀ z, U (d.left z) = l z) ∧ (∀ t, U (d.right t) = r t) ∧
      (∀ x, x ∈ range U ↔ ∀ g, β.map g x = x) :=
  fixed_from_basis l r β d.left d.right d.dense fixL fixR matchZero dense

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
