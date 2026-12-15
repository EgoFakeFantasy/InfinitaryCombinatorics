import InfinitaryCombinatorics.PCF.SlabEscapeProfile

/-!
# One anchored law handles every sufficiently high row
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
structure FloorDeparture (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (d m : ℕ) (α : Point δ)
    (w : ℕ) (Y : Ideal (Point δ)) (t : Point δ) : Prop where
  law : CutLaw (terminalFloor k B R w) i Y
  terminal : HasTrueCofinality (frame (horizontalRow k 0) Y) (length (horizontalRow k 0 t))
  missed : ¬ AtTail (horizontalRow k 0) (terminalFloor k B R d) i (horizontalRow k 0 t)
  bounds : horizontalRow k 0 t < k α ∧ k α < τ
  rows : ∃ a : ℕ, ∀ n ≥ a,
    ∃ s, omegaStep^[m] (k i) ≤ k s ∧ finStep (k s) (n+1) ≤ horizontalRow k 0 t ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) Y) (length (finStep (k s) (n+1))) ∧
      ¬ OnSupport (rowArray k) (addressSlab k B R i d) (finStep (k s) (n+1))

theorem FloorDeparture.grows (h : FloorDeparture k B R i τ d m β w Y j) : d < w :=
  lt_of_not_ge fun hw => h.missed ⟨_,h.law.enlarge (terminalFloor_mono hw),h.terminal⟩

theorem FloorDeparture.no_earlier (h : FloorDeparture k B R i τ d m β w Y j)
    (hk : ∀ j, ℵ₀ ≤ k j) :
    ∃ a ≥ d, ∀ n ≥ a, ∃ s, TailAddress k (terminalFloor k B R w) i n s ∧
      ¬ TailAddress k (terminalFloor k B R d) i n s := by
  obtain ⟨a,ha⟩ := h.rows
  refine ⟨max d a,le_max_left _ _,fun n hn => ?_⟩
  obtain ⟨s,_,_,hs,hout⟩ := ha n (max_le_iff.mp hn).2
  exact ⟨s,⟨_,h.law,hs⟩,fun h' => hout (subset_pcfClosure
    (a := rowArray k) (rowArray_regular hk) _
      (show (s,n+1) ∈ addressSlab k B R i d from
        ⟨n,(max_le_iff.mp hn).1,s,rfl,h'⟩))⟩

end InfinitaryCombinatorics.PCF
