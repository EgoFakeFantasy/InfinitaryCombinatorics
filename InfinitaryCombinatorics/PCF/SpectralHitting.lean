import InfinitaryCombinatorics.PCF.SpectralReturns

/-!
# A full-spectrum hitting criterion for small returns

Take any family of actual labels; it need not be progressive. To get
a small return at a specified rank it suffices to meet the spectrum
of every generator of this rank. The minimum of the small-support
maxima is taken over the original generators, not over the generally
non-progressive family of labels.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ ν θ : Cardinal.{u}} {G : X → Set I} {Λ : Set Cardinal.{u}}

/-- An actual rank is realized on a small part of D exactly when the
label family on D meets the spectrum of every generator at this rank. -/
theorem smallOn_iff_meets_generators
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hi : ℵ₀ ≤ #I) (hb : ∀ x, Possible a (b x)) (hn : Possible a ν) (D : Set X) :
    SmallOn b #I D ν ↔ ∀ T, Generates a ν T → ∃ x ∈ D, OnSupport a T (b x) := by
  classical
  constructor
  · intro h T ht
    by_contra! none
    apply ht.not_on_compl hr hp
    apply h.pullback hr hp hb
    intro x hx
    obtain ⟨_,U,hu,hb'⟩ := hb x
    exact ⟨U,hu,fun p => hu.not_small_and_compl_small (· ∈ T)
      ⟨by_contra fun h' => none x hx ⟨U,hu,h',hb'⟩,p⟩,hb'⟩
  intro hit
  let R (T : Set I) := {x | x ∈ D ∧ OnSupport a T (b x)}
  have get (T : Set I) (ht : Generates a ν T) :
      ∃ ρ, IsGreatest {ξ | SmallOn b #I (R T) ξ} ρ :=
    smallOn_maximum hi le_rfl hr hp hb (by
      obtain ⟨x,hx,h⟩ := hit T ht
      exact ⟨x,hx,h⟩)
  obtain ⟨T₀,ht₀⟩ := progressive_generator hr hp hn
  obtain ⟨ρ₀,h₀⟩ := get T₀ ht₀
  let A := {ρ | ∃ T, Generates a ν T ∧ IsGreatest {ξ | SmallOn b #I (R T) ξ} ρ}
  obtain ⟨ρ,⟨T,ht,hρ⟩,first⟩ := Cardinal.lt_wf.has_min A ⟨ρ₀,T₀,ht₀,h₀⟩
  have small : SmallOn b #I (R T) ρ := hρ.1
  have bound := Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp ht.small ρ
    (small.pullback hr hp hb (fun _ h => h.2)))
  rcases bound.eq_or_lt with he|lt
  · exact he ▸ small.mono (fun _ h => h.1)
  obtain ⟨B,hB⟩ := progressive_generator hr hp (small.possible hr hp hb)
  have rest : Generates a ν (T \ B) := ht.replace
    ((belowIdeal a _).subset_small (below_mono a (Order.succ_le_of_lt lt) _ hB.small)
      (fun _ h => by_contra fun e => h.2 ⟨h.1,e⟩))
    ((belowIdeal a _).subset_small ht.small diff_subset)
  obtain ⟨ξ,hξ⟩ := get _ rest
  have tail : SmallOn b #I (R (T \ B)) ξ := hξ.1
  have low : ξ ≤ ρ := hρ.2 (tail.mono (fun _ h => ⟨h.1,h.2.mono diff_subset⟩))
  obtain rfl := low.eq_or_lt.resolve_right (first ξ ⟨_,rest,hξ⟩)
  exact (hB.not_on_compl hr hp (tail.pullback hr hp hb
    (fun _ h => h.2.mono (fun _ p => p.2)))).elim

end InfinitaryCombinatorics.PCF
