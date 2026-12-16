import InfinitaryCombinatorics.PCF.VerticalScreenLimit

/-!
# Same-law equivalence on arbitrary moving slots above a site-dependent floor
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

def TerminalGate (G : Cardinal.{u} → Set (Point δ × ℕ))
    (μ : Cardinal.{u}) (r : ℕ) (f : Point δ → ℕ) : Prop :=
  ∀ j, ∀ n ≥ f j, LabelScreen G μ (finStep μ (r+1)) (j,n+1) ↔
    LabelScreen G μ (finStep μ (r+1)) (j,0)

theorem CutRowData.gate (h : CutRowData k μ G C) (r : ℕ) :
    ∃ f, TerminalGate G μ r f := by
  choose f hf using fun j => h.screen_limit j r
  exact ⟨f,hf⟩

theorem TerminalGate.exchange (q : TerminalGate G μ r f) (h : CutRowData k μ G C)
    (hs : #X ≤ δ) (hl : L.IsProper)
    (hc : ∀ ξ < μ, L.Eventually (fun x => ξ < k (z x).1))
    (hh : L.Eventually fun x => (z x).2 = 0 ∨ f (z x).1 < (z x).2) :
    HasTrueCofinality (frame (rowArray k ∘ z) L) (length (finStep μ (r+1))) ↔
      HasTrueCofinality (frame (horizontalRow k 0)
        (L.pushforward (Prod.fst ∘ z))) (length (finStep μ (r+1))) := by
  have hp : (L.pushforward (Prod.fst ∘ z)).IsProper := fun ht => hl ht
  have he (x : X) (hx : (z x).2 = 0 ∨ f (z x).1 < (z x).2) :
      LabelScreen G μ (finStep μ (r+1)) (z x) ↔
        LabelScreen G μ (finStep μ (r+1)) ((z x).1,0) := by
    generalize z x = t at *
    rcases t with ⟨j,_|n⟩
    · rfl
    exact q j n (Nat.le_of_lt_succ (hx.resolve_left (Nat.succ_ne_zero _)))
  have hterm := h.top_screen (L := L.pushforward (Prod.fst ∘ z))
    (z := fun j => (j,0)) (mk_ord_toType δ).le hp hc r
  rw [h.top_screen hs hl hc r]
  refine Iff.trans ?_ hterm.symm
  constructor
  · intro hw
    exact L.eventually_mono (L.eventually_and hh hw) fun x hx => (he x hx.1).mp hx.2
  intro hw
  exact L.eventually_mono (L.eventually_and hh
    (show L.Eventually (fun x => LabelScreen G μ (finStep μ (r+1)) ((z x).1,0)) from hw))
      fun x hx => (he x hx.1).mpr hx.2

end InfinitaryCombinatorics.PCF
