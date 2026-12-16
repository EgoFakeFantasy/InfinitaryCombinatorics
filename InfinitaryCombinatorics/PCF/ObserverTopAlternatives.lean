import InfinitaryCombinatorics.PCF.ObserverTerminalFace

/-!
# A unique terminal generator threshold at the uncountable top
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
  {ρ ξ : Cardinal.{u}} {γ : ℕ → Cardinal.{u}}
/-- No restriction to labels below μ. The top threshold must not be
confused with a deficient prefix value. -/
structure ObserverValue (G : Cardinal.{u} → Set (Point δ × ℕ)) (H : Set (Point δ))
    (τ : Cardinal.{u}) : Prop where
  regular : τ.IsRegular
  accept : ∀ l ∈ H, (l,0) ∈ G τ
  reject : ∀ ν < τ, ∃ l ∈ H, (l,0) ∉ G ν

theorem ObserverValue.unique (h : ObserverValue G H τ) (h' : ObserverValue G H ν) :
    τ = ν := by
  rcases lt_trichotomy τ ν with he|he|he
  · obtain ⟨j,hj,hj'⟩ := h'.reject τ he
    exact (hj' (h.accept j hj)).elim
  · exact he
  obtain ⟨j,hj,hj'⟩ := h.reject ν he
  exact (hj' (h'.accept j hj)).elim

theorem ObserverValue.above (h : ObserverValue G H τ)
    (ha : ObserverAtlas k μ G E S H d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hg : StrictMono k)
    (hs : μ.IsSingular) (hco : ∀ ξ < μ, ∃ i, ξ < k i) : μ < τ := by
  refine lt_of_le_of_ne (le_of_not_gt ?_) (fun he => hs.2 (he.symm ▸ h.regular).cof_ord)
  intro hlt
  obtain ⟨i,hi⟩ := hco _ hlt
  obtain ⟨j,hj,hij⟩ := stationary_isCofinal ha.stationary i
  have hv : horizontalRow k 0 j ≤ τ :=
    (ha.observer.system.generates τ).le (rowArray_regular hk) (h.accept j hj)
  exact ((hi.trans_le (hg.monotone hij)).trans (base_lt_horizontalRow k 0 j)).not_ge hv

end InfinitaryCombinatorics.PCF
