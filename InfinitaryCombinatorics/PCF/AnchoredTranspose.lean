import InfinitaryCombinatorics.PCF.ColumnPanelScreen

/-!
# Height laws may vary arbitrarily from one anchor to the next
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
theorem ExactPanel.transposed (h : ExactPanel k μ B R i U τ V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (hτ : TerminalDefect k μ U τ) (hJ : ∀ j, FreeHeights (J j)) :
    HasTrueCofinality
      (frame (rowArray k) (U.fubini fun j => heightsOutside (V j) (J j))) (length τ) := by
  let W (j) := heightsOutside (V j) (J j)
  have hH : (U.fubini W).IsUltrafilterDual :=
    hu.fubini W (fun j => (hJ j).left (h.law j).ultra)
  obtain ⟨γ,_,hv⟩ := ultra_tcf_indexed (rowArray_regular hk) hH
  have hmem := terminal_generator_large hk hp hB
    (hu.fubini V (fun j => (h.law j).ultra)) h.joint_value
  have hle : γ ≤ τ := by
    apply hB.tcf_le_of_mem hH hv
    apply (Ideal.fubini_eventually_iff U W _).mpr
    apply U.eventually_mono (U.eventually_and h.anchored
      ((Ideal.fubini_eventually_iff U V _).mp hmem))
    rintro j ⟨⟨Y,_,w,hp',hy,_⟩,hj⟩
    apply (Ideal.fubini_eventually_iff (J j) (heightSlice (V j)) _).mpr
    apply (J j).eventually_mono ((hJ j).tail w)
    intro n hn
    change (V j).Eventually fun t => (t,n.down+1) ∈ B τ
    exact (V j).eventually_mono ((V j).eventually_and hy.sites hj)
      fun t h' => hB.transitive _ (t,0) h'.2 (hp'.tail t h'.1.1 _ hn)
  have hγ := (hH.small_or_compl_small _).resolve_left
    (ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp) (hB.generates γ) hH hv)
  have hge : τ ≤ γ := by
    apply terminal_le_of_mem hk hp hB hu hτ.value
    apply U.eventually_mono (U.eventually_and h.anchored
      ((Ideal.fubini_eventually_iff U W _).mp hγ))
    rintro j ⟨⟨_,_,_,_,_,ha⟩,hj⟩
    exact (hJ j).row hk hw hB (hle.trans_lt hτ.below) ha hj
  exact (le_antisymm hle hge) ▸ hv

end InfinitaryCombinatorics.PCF
