import InfinitaryCombinatorics.PCF.MenuColumn

/-!
# Keep the raw terminal and a full final segment of fixed finite rows
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {r : ℕ → ℕ} {h t : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{u}}
  {p y y' : Point δ → Cardinal.{u}} {D : Point δ → Ideal (Point δ)}
  {d : ℕ → ProfileRequest k e x L c a R} {M : Set ℕ}
  {η : ℕ → Point δ → Cardinal.{u}} {u : Point δ → ℕ}
  {V : Set (Point δ)} {F : Cardinal.{u} → Set ((Point δ × ℕ) ⊕ (Point δ × ℕ))}

/-- Slot zero is the raw terminal. Slot m+1 has finite exponent
a+m+2: this ensures the lower bound strictly exceeds the terminal. -/
def menuSlot (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => a+m+2

theorem FullRowsOn.above_menu (v : FullRowsOn k J i a τ) (m : ℕ) :
    ∃ ν, HasTrueCofinality (frame (horizontalRow k (menuSlot a m)) J) (length ν) ∧
      Order.succ (omegaStep (k i)) < ν := by
  cases m with
  | zero =>
    refine ⟨τ,v.1,?_⟩
    exact (show finStep (omegaStep (k i)) 1 < _ from finStep_lt_omegaStep _ _).trans v.2.1
  | succ m =>
    obtain ⟨ν,_,ht,hl⟩ := v.2.2 (a+m+1) (by omega)
    refine ⟨ν,ht,?_⟩
    exact (finStep_strictMono (omegaStep (k i)) (show 1 < a+m+1+1 by omega)).trans_le hl

theorem FullRowsOn.avoid_menu (v : FullRowsOn k J i a τ) (p : MenuAtlas k i g F)
    (hj : J.IsProper) (N m : ℕ) :
    J.Eventually fun l => menuRaw (menuSlot a m) l ∉ MenuHats (k i) F N := by
  obtain ⟨ν,ht,hh⟩ := v.above_menu m
  have hw := p.push hj (menuRaw (menuSlot a m)) ht
  exact p.matrix.cover_away (hj.pushforward _) hw hh N

end InfinitaryCombinatorics.PCF
