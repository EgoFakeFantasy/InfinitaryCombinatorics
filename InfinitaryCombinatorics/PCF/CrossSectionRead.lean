import InfinitaryCombinatorics.PCF.FixedFloorMargins

/-!
# A single numerical threshold separates every fixed high row from the diagonal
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
theorem fixed_rows_strict (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (ht : τ < μ)
    (hdom : ∀ t ∈ T, t < i → (t,0) ∈ B τ)
    (hr : ∀ n : ℕ, ∀ ν < μ, OnSupport (fun j => finStep (k j) (n+1)) T ν →
      ν ∈ range (fun j => finStep (k j) (n+1))) (d : ℕ) :
    ∃ a ≥ d, ∀ n ≥ a, ∀ V, CutLaw (terminalFloor k B T d) i V →
      ∃ s, finStep (k s) (n+1) < τ ∧ HasTrueCofinality
        (frame (pairedRow k (fun _ => n)) V) (length (finStep (k s) (n+1))) := by
  obtain ⟨m,hm⟩ := bounded_finStep_height τ
  refine ⟨max m d,le_max_right _ _,fun n hn V hV => ?_⟩
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
    (fun j => rowArray_regular hk (j,n+1)) hV.ultra
  have he : V.Eventually fun t => (t,n+1) ∈ B τ :=
    V.eventually_mono hV.sites fun t hx =>
      hB.transitive _ (t,0) (hdom t hx.1.1 hx.2) (hx.1.2 n (max_le_iff.mp hn).2)
  have hle := pairedRow_le_of_generator hk hp hB hV.ultra hν he
  have ha : AtTail (pairedRow k (fun _ => n)) T i ν :=
    ⟨V,hV.enlarge (fun _ hx => hx.1),hν⟩
  obtain ⟨s,hs⟩ := hr n ν (hle.trans_lt ht) ha.onSupport
  refine ⟨s,lt_of_le_of_ne (hs.le.trans hle) (hm n (max_le_iff.mp hn).1 _),?_⟩
  change finStep (k s) (n+1) = ν at hs
  rw [hs]
  exact hν

end InfinitaryCombinatorics.PCF
