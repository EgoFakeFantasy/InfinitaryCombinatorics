import InfinitaryCombinatorics.PCF.LayerCounting

/-!
# Purification of a cofinal set of narrow heights by finite descent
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
structure PurifiedBand (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u})
    (F : Set Cardinal.{u}) (Z : Set ℕ) : Prop where
  finite : F.Finite
  small : ∀ ν ∈ F, ν < τ
  cofinal : IsCofinal Z
  disjoint : ∀ ν < τ, ∃ a, ∀ n ≥ a, n ∈ Z →
    ∀ x ∈ cleanLayer k B R i τ F n, (x,n+1) ∉ B ν

theorem LayerWidth.purify (h : LayerWidth k B R i τ F Z N) (hg : StrictMono k)
    (hf : F.Finite) (hl : ∀ ν ∈ F, ν < τ) (hz : IsCofinal Z) :
    ∃ G Y, F ⊆ G ∧ Y ⊆ Z ∧ PurifiedBand k B R i τ G Y := by
  induction N generalizing F Z with
  | zero =>
    refine ⟨F,Z,Subset.rfl,Subset.rfl,hf,hl,hz,fun _ _ => ⟨0,?_⟩⟩
    intro n _ hn x hx
    obtain ⟨z,hz'⟩ := h n hn
    obtain ⟨e,_⟩ := hz' x hx
    exact Fin.elim0 e
  | succ N ih =>
    by_cases hhit : ∃ ν < τ, IsCofinal (struckLayers k B R i τ F Z ν)
    · obtain ⟨ν,hν,hn⟩ := hhit
      have hs : ∀ γ ∈ insert ν F, γ < τ := by
        rintro γ (rfl|hγ)
        · exact hν
        exact hl γ hγ
      obtain ⟨G,Y,hG,hY,hclean⟩ := ih (h.drop hg ν) (hf.insert _) hs hn
      exact ⟨G,Y,(subset_insert _ _).trans hG,fun _ hy => (hY hy).1,hclean⟩
    refine ⟨F,Z,Subset.rfl,Subset.rfl,hf,hl,hz,?_⟩
    intro ν hν
    by_contra h'
    apply hhit
    refine ⟨ν,hν,?_⟩
    intro a
    push Not at h'
    obtain ⟨n,ha,hn,x,hx,hx'⟩ := h' a
    exact ⟨n,⟨hn,x,hx,hx'⟩,ha⟩

end InfinitaryCombinatorics.PCF
