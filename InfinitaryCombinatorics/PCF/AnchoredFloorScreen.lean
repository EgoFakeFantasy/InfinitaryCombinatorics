import InfinitaryCombinatorics.PCF.RightmostFloorLift

/-!
# A finite lower cover can be avoided at the anchor and along its whole vertical tail
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
def MissFloor (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (F : Set (Point δ)) (j : Point δ) : Prop :=
  ∀ t ∈ F, (j,0) ∉ B (horizontalRow k 0 t)

theorem FloorCover.missed (h : FloorCover k B C i τ F)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    U.Eventually (MissFloor k B F) := by
  classical
  apply (hu.eventually_or_eventually_not (MissFloor k B F)).resolve_right
  intro hcov
  obtain ⟨t,ht',hm⟩ := hu.exists_eventually_of_finset_cover
    (P := fun t j => (j,0) ∈ B (horizontalRow k 0 t)) h.finite.toFinset
    (U.eventually_mono hcov (by
      intro j hj
      unfold MissFloor at hj
      push Not at hj
      obtain ⟨x,hx,hx'⟩ := hj
      exact ⟨x,h.finite.mem_toFinset.mpr hx,hx'⟩))
  exact (h.label _ (h.finite.mem_toFinset.mp ht')).1.not_ge
    (terminal_le_of_mem hk hp hB hu ht hm)

theorem MissFloor.rows (h : MissFloor k B F j) (hf : F.Finite)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) :
    ∃ a, ∀ n ≥ a, ∀ t ∈ F, (j,n+1) ∉ B (horizontalRow k 0 t) := by
  classical
  choose! a ha using fun t ht => missing_pure_tail hk hw hB (h t ht)
  obtain ⟨m,hm⟩ := (hf.image a).bddAbove
  exact ⟨m,fun n hn t ht => ha t ht n ((hm (mem_image_of_mem a ht)).trans hn)⟩

end InfinitaryCombinatorics.PCF
