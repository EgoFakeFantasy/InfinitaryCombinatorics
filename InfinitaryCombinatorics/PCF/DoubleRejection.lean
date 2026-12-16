import InfinitaryCombinatorics.PCF.ReverseGate

/-!
# The original centre exits both finite blocks
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
  {A : Type u} {J' : Ideal A} {p : A → Point δ × ℕ}
  {r m g : ℕ → ℕ} {z : Point δ → Point δ} {B : Point δ → ℕ}
  {τ₀ : Cardinal.{u}} {r₀ : ℕ}
def DoubleRejection (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (i : Point δ) (n : ℕ) (x : Point δ × ℕ) : Prop :=
  x ∉ cutHats k G i ∧ ∀ q < n, x ∉ G (finStep (omegaStep (k i)) (q+1))

theorem DelayedReading.centre {r₀ : ℕ} (v : DelayedReading k W s i U n r₀ ν)
    (hn : 0 < n) (h : CutRowData k μ G C) (w : CutLaw T i U) :
    U.Eventually fun j => DoubleRejection k G i n (j,n+1) := by
  have htop : horizontalRow k 0 i < ν := by
    exact (finStep_strictMono (omegaStep (k i)) (Nat.succ_lt_succ hn)).trans_le v.large
  have hw := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size)
    (h.array_small (show #(Point δ) ≤ δ from (mk_ord_toType _).le))
    w.ultra.1 (fun j => (j,n+1))).mp v.direct
  have h₁ : U.Eventually fun j => (j,n+1) ∉ cutHats k G i := by
    apply (w.ultra.eventually_or_eventually_not (fun j => (j,n+1) ∈ cutHats k G i)).resolve_left
    exact fun hh => htop.not_ge (h.hats_ceiling w.ultra v.direct hh)
  apply U.eventually_mono (U.eventually_and h₁ (eventually_below_finStep
    (χ := omegaStep (k i)) (P := fun j ξ => (j,n+1) ∉ G ξ) hw.2 n))
  exact fun _ hx => ⟨hx.1,fun q hq =>
    hx.2 q hq ((finStep_strictMono _ (Nat.succ_lt_succ hq)).trans_le v.large)⟩

end InfinitaryCombinatorics.PCF
