import InfinitaryCombinatorics.PCF.TailPacketAssembly

/-!
# The same chosen address dominates the actual inner cofinality

No height-dependent replacement of the inner law is used.
The comparison transfers every block test separately.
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
theorem PanelPacket.growth (h : PanelPacket k B R i U τ G V F y)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hx : ExactPanel k μ B R i U τ V b)
    (m : ℕ) :
    U.Eventually fun j => ∃ a : ℕ, ∀ n ≥ a,
      y j n ∈ G n ∧ omegaStep^[m] (k i) ≤ k (y j n) := by
  apply U.eventually_mono (U.eventually_and h.chosen (hx.exits m))
  rintro j ⟨⟨a,ha⟩,σ,_,_,d,hd⟩
  refine ⟨max a d,fun n hn => ?_⟩
  have hc := ha n (max_le_iff.mp hn).1
  obtain ⟨t,ht,_,_,hv⟩ := hd n (max_le_iff.mp hn).2
  have hle := pairedRow_le_of_generator hk hp hB (hx.law j).ultra hv hc.2.2
  exact ⟨hc.1,ht.trans ((finStep_strictMono_base (n+1)).le_iff_le.mp hle)⟩

theorem PanelPacket.above (h : PanelPacket k B R i U τ G V F y)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hx : ExactPanel k μ B R i U τ V b)
    (hu : U.IsUltrafilterDual) (hc : UniformPacketCut k y U Z γ) (m : ℕ) :
    omegaStep^[m] (k i) < γ := by
  by_contra hn
  apply hu.1.not_eventually_false
  apply U.eventually_mono (U.eventually_and (h.growth hk hp hB hx m)
    (hc.1.2 Z Subset.rfl hc.1.1))
  rintro j ⟨⟨a,ha⟩,hz⟩
  obtain ⟨n,⟨_,hln⟩,hge⟩ := hz a
  exact hn (((ha n hge).2.trans_lt (lt_finStep_succ (k (y j n)) n)).trans hln)

end InfinitaryCombinatorics.PCF
