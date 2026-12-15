import InfinitaryCombinatorics.PCF.FloorReadoutAvoid

/-!
# Simultaneous deletion of all alternative bounded-floor addresses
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

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
theorem AllSlabsLow.delete (h : AllSlabsLow k B R i τ)
    (ht : OnSupport (rowArray k) L' τ) (d : ℕ) :
    OnSupport (rowArray k) (L' \ addressSlab k B R i d) τ := by
  obtain ⟨H,hu,hs,hv⟩ := ht
  have he : H.Eventually L' :=
    not_not.mp fun hh => hs ((hu.small_iff_not_eventually _).mpr hh)
  exact ⟨H,hu,fun hh => (hu.small_iff_not_eventually _).mp hh
    (H.eventually_and he (h.avoid hu hv d)),hv⟩

theorem AllSlabsLow.late (h : AllSlabsLow k B R i τ)
    (hp : FiniteRowPacket k (R ∩ Iio i) τ G) (d : ℕ) :
    ∃ a, ∀ n ≥ a, ∃ s ∈ G n, ¬ TailAddress k (terminalFloor k B R d) i n s := by
  by_contra! hn
  let L := {n | d ≤ n ∧ ∀ s ∈ G n, TailAddress k (terminalFloor k B R d) i n s}
  have hL : IsCofinal L := by
    intro a
    obtain ⟨n,hn',he⟩ := hn (max a d)
    exact ⟨n,⟨(max_le_iff.mp hn').2,he⟩,(max_le_iff.mp hn').1⟩
  obtain ⟨_,_,_,ha⟩ := h d
  obtain ⟨_,_,hle,hlt⟩ := ha τ ((hp.2.2.2 L hL).mono (by
    intro x hx
    obtain ⟨n,hn',s,hs,rfl⟩ := mem_iUnion₂.mp hx
    exact ⟨n,hn'.1,s,rfl,hn'.2 s hs⟩))
  exact hlt.not_ge hle

end InfinitaryCombinatorics.PCF
