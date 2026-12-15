import InfinitaryCombinatorics.PCF.FinitePanelScreen

/-!
# Recover arbitrarily large finite windows under one outer law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
theorem StablePanelLaw.screen (h : StablePanelLaw k μ B Y₀ i τ U)
    (hs : FloorPanelStack k μ B R d Y₀) (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E)
    (hk : ∀ t, ℵ₀ ≤ k t) (hp : ∀ t, #(Point δ) < k t)
    (hw : ∀ t, pseudopower (omegaStep (k t)) = Order.succ (omegaStep (k t)))
    (hB : JechSystem (rowArray k) B) {a : ℕ}
    (hv : ∀ n ≥ a, HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length (q n)))
    (hl : ∀ n ≥ a, q n < μ) (N : ℕ) :
    ∃ m, FinitePanelScreen k μ B Y₀ i U τ q a N m := by
  induction N with
  | zero =>
      exact ⟨0,U.eventually_of_forall (fun _ _ _ hn => (Nat.not_lt_zero _ hn).elim),
        fun _ _ hn => (Nat.not_lt_zero _ hn).elim⟩
  | succ N ih =>
      obtain ⟨m,hx,hx'⟩ := ih
      by_cases hn : a ≤ N
      · obtain ⟨r,hr⟩ := h.uniform_value hs hdm hRE hk hp hw hB (hv N hn) (hl N hn)
        obtain ⟨t,ht⟩ := h.fixed N
        let D := max (max m r) t
        have hm : m ≤ D := (le_max_left _ _).trans (le_max_left _ _)
        have hr' : r ≤ D := (le_max_right _ _).trans (le_max_left _ _)
        refine ⟨D,U.eventually_mono (U.eventually_and hx (hr D hr')) ?_,?_⟩
        · intro j hj n ha hlt
          rcases (Nat.le_of_lt_succ hlt).eq_or_lt with rfl|hlt'
          · exact hj.2.deep hs.anti
          exact (hj.1 n ha hlt').weaken hm
        intro n ha hlt l hle V b hx''
        rcases (Nat.le_of_lt_succ hlt).eq_or_lt with rfl|hlt'
        · exact (ht l ((le_max_right _ _).trans hle) V b hx'').read_panel hk hp
            (h.cut 0).ultra hx''.toTerminalPanel (hv _ hn) (hl _ hn)
        exact hx' n ha hlt' l (hm.trans hle) V b hx''
      have hn' (n) (ha : a ≤ n) (hlt : n < N+1) : n < N :=
        (Nat.le_of_lt_succ hlt).lt_of_ne (fun he => hn (ha.trans_eq he))
      exact ⟨m,U.eventually_mono hx (fun _ hj n ha hlt => hj n ha (hn' n ha hlt)),
        fun n ha hlt => hx' n ha (hn' n ha hlt)⟩

end InfinitaryCombinatorics.PCF
