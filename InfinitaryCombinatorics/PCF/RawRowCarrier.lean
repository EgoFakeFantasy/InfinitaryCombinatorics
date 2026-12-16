import InfinitaryCombinatorics.PCF.RawFamilyEscape

/-!
# A common raw carrier and a pointwise height on the original sites
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
  {P R : Finset Cardinal.{u}} {x : Point δ} {z : Point δ → ℕ}
/-- The anchor, not a choice of particular tail law, forces all
later relays to carry the same Y. The height is allowed to vary
with the raw input l. -/
structure RawRowCarrier (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (Q : Set (Point δ))
    (P : Finset Cardinal.{u}) (x : Point δ) (Y : Set (Point δ))
    (z : Point δ → ℕ) : Prop where
  anchor : x ∈ Y
  sites : ∀ l, l ∈ Y ↔ l ∈ Q ∧ ∀ γ ∈ P, (l,0) ∉ G γ
  rows : ∀ l ∈ Y, ∀ n : ℕ, n = 0 ∨ z l < n →
    (l,n) ∈ G (horizontalRow k 0 l) ∧ ∀ γ ∈ P, (l,n) ∉ G γ

theorem CutRowData.carrier (h : CutRowData k μ G C)
    (hx : x ∈ Q) (hp : ∀ γ ∈ P, (x,0) ∉ G γ) :
    ∃ Y z, RawRowCarrier k G Q P x Y z := by
  classical
  let A := fun l => ∀ γ ∈ P, (l,0) ∉ G γ
  let Y := {l ∈ Q | A l}
  have aux (l : Point δ) : ∃ d : ℕ, A l → ∀ m ≥ d,
      (l,m+1) ∈ G (horizontalRow k 0 l) ∧ ∀ γ ∈ P, (l,m+1) ∉ G γ := by
    by_cases hl : A l
    · obtain ⟨a,ha⟩ := missing_screen_tail h.aleph h.vertical h.system hl 0
      obtain ⟨u,hu⟩ := omegaStep_tail (h.aleph l) (rowArray_regular h.aleph)
        (rowArray_progressive h.aleph h.size) (h.vertical l)
        (r := fun n => (l,n+1)) (fun _ => rfl) (h.system.generates _)
      exact ⟨max a u,fun _ m hm => ⟨hu m ((le_max_right _ _).trans hm),
        (ha m ((le_max_left _ _).trans hm)).2⟩⟩
    exact ⟨0,fun hn => (hl hn).elim⟩
  choose z hz using aux
  refine ⟨Y,z,⟨hx,hp⟩,fun _ => Iff.rfl,?_⟩
  rintro l hl (_|m) hn
  · exact ⟨(h.system.generates _).fiber (rowArray_regular h.aleph)
      (rowArray_progressive h.aleph h.size) rfl,hl.2⟩
  exact hz l hl.2 m (Nat.le_of_lt_succ (hn.resolve_left (Nat.succ_ne_zero _)))

end InfinitaryCombinatorics.PCF
