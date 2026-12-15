import InfinitaryCombinatorics.PCF.UniformFloorEscape

/-!
# The two literal Fubini orders of the inner source law and a height law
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
structure FreeHeights (L : Ideal (ULift.{u} ℕ)) : Prop where
  ultra : L.IsUltrafilterDual
  tail : ∀ n : ℕ, L.Eventually fun m => n ≤ m.down

def heightSlice (U : Ideal (Point δ)) (n : ULift.{u} ℕ) : Ideal (Point δ × ℕ) :=
  U.pushforward fun t => (t,n.down+1)

def siteColumn (L : Ideal (ULift.{u} ℕ)) (t : Point δ) : Ideal (Point δ × ℕ) :=
  L.pushforward fun n => (t,n.down+1)

def heightsOutside (U : Ideal (Point δ)) (L : Ideal (ULift.{u} ℕ)) : Ideal (Point δ × ℕ) :=
  L.fubini (heightSlice U)

def sitesOutside (U : Ideal (Point δ)) (L : Ideal (ULift.{u} ℕ)) : Ideal (Point δ × ℕ) :=
  U.fubini (siteColumn L)

theorem FreeHeights.left (h : FreeHeights L) (hU : U.IsUltrafilterDual) :
    (heightsOutside U L).IsUltrafilterDual :=
  h.ultra.fubini _ (fun _ => hU.pushforward _)

theorem FreeHeights.right (h : FreeHeights L) (hU : U.IsUltrafilterDual) :
    (sitesOutside U L).IsUltrafilterDual :=
  hU.fubini _ (fun _ => h.ultra.pushforward _)

theorem FreeHeights.terminal (h : FreeHeights L) (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B)
    (he : (siteColumn L j).Eventually (B ν)) : (j,0) ∈ B ν := by
  by_contra hn
  obtain ⟨m,hm⟩ := missing_pure_tail hk hw hB hn
  exact h.ultra.1.not_eventually_of_forall_not
    (P := fun n => m ≤ n.down ∧ (j,n.down+1) ∈ B ν)
    (fun n hn' => hm n.down hn'.1 hn'.2) (L.eventually_and (h.tail m) he)

theorem FreeHeights.row (h : FreeHeights L) (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hl : ν < μ) (ha : RowAnchor μ B j U)
    (he : (heightsOutside U L).Eventually (B ν)) : (j,0) ∈ B ν := by
  apply h.terminal hk hw hB
  change L.Eventually fun n => (j,n.down+1) ∈ B ν
  exact L.eventually_mono ((Ideal.fubini_eventually_iff L (heightSlice U) _).mp he)
    (fun n hn => ha n.down ν hl hn)

end InfinitaryCombinatorics.PCF
