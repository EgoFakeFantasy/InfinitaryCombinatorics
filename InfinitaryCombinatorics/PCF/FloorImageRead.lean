import InfinitaryCombinatorics.PCF.TerminalFloorDichotomy

/-!
# All terminal addresses obtained on some bounded floor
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
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
def floorImage (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) : Set (Point δ) :=
  ⋃ d : ℕ, tailImage (horizontalRow k 0) (terminalFloor k B R d) i

theorem FloorAtlas.sub_image (h : FloorAtlas k B R T i τ F) :
    (⋃ d, F d) ⊆ floorImage k B R i := by
  intro t ht
  obtain ⟨d,hd⟩ := mem_iUnion.mp ht
  exact mem_iUnion.mpr ⟨d,((h.cover d).label t hd).2⟩

theorem FloorAtlas.raise_image (h : FloorAtlas k B R T i τ F)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) :
    ∃ g : Point δ → Point δ, ∀ j ∈ floorImage k B R i, g j ∈ ⋃ d, F d ∧
      TerminalTest k B (g j) j ∧ horizontalRow k 0 j ≤ horizontalRow k 0 (g j) := by
  classical
  have aux (j : Point δ) : ∃ t, j ∈ floorImage k B R i → t ∈ ⋃ d, F d ∧
      TerminalTest k B t j ∧ horizontalRow k 0 j ≤ horizontalRow k 0 t := by
    by_cases hj : j ∈ floorImage k B R i
    · obtain ⟨d,hd⟩ := mem_iUnion.mp hj
      obtain ⟨V,hV,hv⟩ := hd
      obtain ⟨s,hs,he⟩ := (h.cover d).covers V hV
      refine ⟨s,fun _ => ⟨mem_iUnion.mpr ⟨d,hs⟩,?_,
        terminal_le_of_mem hk hp hB hV.ultra hv he⟩⟩
      unfold TerminalTest
      rw [← hB.closed _]
      change OnSupport (rowArray k) (B _) (rowArray k (j,0))
      have hf (x) : #(Point δ) < rowArray k x := by
        rcases x with ⟨u,_|n⟩
        · exact (hp u).trans ((lt_omegaStep _).trans (Order.lt_succ _))
        exact (hp u).trans (lt_finStep_succ _ _)
      have hz := hV.ultra.pushforward (fun x => (x,0))
      exact ⟨_,hz,fun hn => (hz.small_iff_not_eventually _).mp hn he,
        (readout_tcf_iff (fun x => (x,0)) (rowArray_regular hk) hf hV.ultra _).mpr hv⟩
    exact ⟨j,fun hx => (hj hx).elim⟩
  exact Classical.axiomOfChoice aux

end InfinitaryCombinatorics.PCF
