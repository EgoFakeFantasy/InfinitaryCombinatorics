import InfinitaryCombinatorics.PCF.NarrowPanelTrace

/-!
# Cofinal traces of one height profile and their exact values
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
def HeightHit (a : ULift.{u} ℕ → Cardinal.{u}) (Z : Set ℕ) (ν : Cardinal.{u}) : Prop :=
  ∃ L : Ideal (ULift.{u} ℕ), L.IsUltrafilterDual ∧ (heightFr Z).Le L ∧
    HasTrueCofinality (frame a L) (length ν)

theorem heightFr_le_of_tail (h : ∃ d, ∀ n ≥ d, n ∈ Y → n ∈ Z) :
    (heightFr.{u} Z).Le (heightFr Y) := by
  obtain ⟨d,hd⟩ := h
  rintro _ ⟨m,hm⟩
  refine ⟨max d m,?_⟩
  intro n hn hy
  exact hm n (le_of_max_le_right hn) (hd n (le_of_max_le_left hn) hy)

theorem HeightHit.lift (h : HeightHit a Y ν)
    (ht : ∃ d, ∀ n ≥ d, n ∈ Y → n ∈ Z) : HeightHit a Z ν := by
  obtain ⟨L,hL,hl,hv⟩ := h
  exact ⟨L,hL,fun _ hx => hl _ (heightFr_le_of_tail ht _ hx),hv⟩

theorem HeightHit.sub (h : HeightHit a Y ν) (hs : Y ⊆ Z) : HeightHit a Z ν :=
  h.lift ⟨0,fun _ _ h' => hs h'⟩

theorem heightTrace_of_unique (hr : ∀ t, (a t).IsRegular)
    (hp : ∀ t, #(ULift.{u} ℕ) < a t) (hz : IsCofinal Z)
    (h : ∀ γ, HeightHit a Z γ → γ = ν) :
    SpectralTrace a (heightFr Z) ν ν := by
  refine ⟨fun W hw hl γ ht => ⟨(h _ ⟨W,hw,hl,ht⟩).ge,(h _ ⟨W,hw,hl,ht⟩).le⟩,?_⟩
  intro _
  apply tcf_of_all_extensions hr hp (heightFr_proper hz)
  intro W hw hl
  obtain ⟨ρ,_,hv⟩ := ultra_tcf_indexed hr hw
  exact (h ρ ⟨W,hw,hl,hv⟩) ▸ hv

theorem HeightHit.eq_of_trace (h : HeightHit a Z γ) (ht : SpectralTrace a (heightFr Z) ν ν) :
    γ = ν := by
  obtain ⟨L,hL,hl,he⟩ := h
  obtain ⟨h₁,h₂⟩ := ht.1 L hL hl _ he
  exact le_antisymm h₂ h₁

end InfinitaryCombinatorics.PCF
