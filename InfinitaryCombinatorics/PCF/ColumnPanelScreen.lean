import InfinitaryCombinatorics.PCF.ColumnPanelRead

/-!
# An anchored profile is capped by its own terminal value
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


  {S' : Set ℕ} {N : ℕ} {X' : Ideal (Point δ)} {L : Ideal (ULift.{u} ℕ)}
  {J : Point δ → Ideal (ULift.{u} ℕ)} {H : Point δ → Ideal (Point δ × ℕ)}
  {c : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {t : ℕ → Fin N → Cardinal.{u}}
theorem TerminalPanel.heights_top (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hJ : ∀ j, FreeHeights (J j)) :
    U.Eventually fun j => (heightsOutside (V j) (J j)).Eventually (B (b j)) := by
  apply U.eventually_mono h.anchored
  rintro j ⟨Y,_,w,hp',hv,_⟩
  have ht := terminal_generator_large hk hp hB hv.ultra (h.value j)
  apply (Ideal.fubini_eventually_iff (J j) (heightSlice (V j)) _).mpr
  apply (J j).eventually_mono ((hJ j).tail w)
  intro n hn
  change (V j).Eventually fun t => (t,n.down+1) ∈ B (b j)
  exact (V j).eventually_mono ((V j).eventually_and hv.sites ht)
    fun t h' => hB.transitive _ (t,0) h'.2 (hp'.tail t h'.1.1 _ hn)

theorem TerminalPanel.heights_cap (h : TerminalPanel k μ B R i U V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hJ : ∀ j, FreeHeights (J j))
    (hc : ∀ j, HasTrueCofinality (frame (rowArray k) (heightsOutside (V j) (J j))) (length (c j))) :
    U.Eventually fun j => c j ≤ b j :=
  U.eventually_mono (h.heights_top hk hp hB hJ)
    fun j hj => hB.tcf_le_of_mem ((hJ j).left (h.law j).ultra) (hc j) hj

end InfinitaryCombinatorics.PCF
