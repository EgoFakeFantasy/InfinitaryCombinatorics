import InfinitaryCombinatorics.PCF.TerminalPlateau

/-!
# Simultaneous truth on every cofinal proper law using only active slots
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem TerminalPlateau.read (q : TerminalPlateau G μ T r d)
    (h : CutRowData k μ G C) (hs : #X ≤ δ) (hl : L.IsProper)
    (hc : ∀ ξ < μ, L.Eventually fun x => ξ < k (z x).1)
    (ht : L.Eventually fun x => (z x).1 ∈ T)
    (he : L.Eventually fun x => (z x).2 = 0 ∨ d < (z x).2) :
    HasTrueCofinality (frame (rowArray k ∘ z) L) (length (finStep μ (r+1))) := by
  rw [h.top_screen hs hl hc r]
  refine L.eventually_mono (L.eventually_and ht he) ?_
  intro x hx
  generalize z x = t at *
  rcases t with ⟨j,_|n⟩
  · exact q.terminal j hx.1
  exact q.late j hx.1 n (Nat.le_of_lt_succ (hx.2.resolve_left (Nat.succ_ne_zero _)))

theorem TerminalPlateau.fixed (q : TerminalPlateau G μ T r d) (h : CutRowData k μ G C)
    (hv : V.IsProper) (hc : ∀ ξ < μ, V.Eventually fun j => ξ < k j)
    (ht : V.Eventually T) {m : ℕ} (hm : m = 0 ∨ d < m) :
    HasTrueCofinality (frame (horizontalRow k m) V) (length (finStep μ (r+1))) :=
  q.read (z := fun j => (j,m)) h (mk_ord_toType δ).le hv hc ht (V.eventually_of_forall fun _ => hm)

end InfinitaryCombinatorics.PCF
