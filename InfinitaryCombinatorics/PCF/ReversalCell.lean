import InfinitaryCombinatorics.PCF.DoubleRejectionBound

/-!
# One fixed-column test on all three original stations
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
def ReversalCell (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (i : Point δ) (s : ℕ → Point δ → Point δ) (n r : ℕ) (l j : Point δ) : Prop :=
  l < j ∧ j < s n j ∧ s n j < i ∧ omegaStep (k j) ≤ k (s n j) ∧
    FloorPass (k i) G r (l,n+1) ∧ FloorPass (k i) G r (s n j,n+1) ∧
    DoubleRejection k G i n (j,n+1)

theorem DelayedReading.cell (v : DelayedReading k W s i U n r₀ ν)
    (h : CutRowData k μ G C) (w : CutLaw T i U) (hn : 0 < n)
    (u : LateCutKernel k E T a W) :
    U.Eventually fun j => (W j).Eventually fun l => ReversalCell k G i s n r₀ l j := by
  have hp := (mk_ord_toType δ).le
  have hl := h.floor_of_read hp (w.ultra.fubini W u.ultra).1 (i := i) (fun j => (j,n+1))
    v.summed
  have hr := h.floor_of_read hp w.ultra.1 (i := i) (fun j => (s n j,n+1)) v.delayed
  rw [Ideal.fubini_eventually_iff] at hl
  apply U.eventually_mono (U.eventually_and w.sites (U.eventually_and v.addresses
    (U.eventually_and hl (U.eventually_and hr (v.centre hn h w)))))
  intro j hj
  obtain ⟨hj,⟨hj₁,hj₂,hj₃,_⟩,hl,hr,hc⟩ := hj
  exact (W j).eventually_mono ((W j).eventually_and (u.actual j hj.1).1.sites hl)
    fun _ hx => ⟨hx.1.2,hj₁,hj₂,hj₃,hx.2,hr,hc⟩

end InfinitaryCombinatorics.PCF
