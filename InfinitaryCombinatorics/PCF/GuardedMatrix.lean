import InfinitaryCombinatorics.PCF.GuardedRowCover

/-!
# Finite packet support by compression on every cofinal height set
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
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
theorem GuardedLabels.packet_bound (h : GuardedLabels k B R i τ q G) (S : Set ℕ) :
    packetIndex G S ⊆ B τ := by
  intro x hx
  obtain ⟨n,_,j,hj,rfl⟩ := mem_iUnion₂.mp hx
  exact (h.labels n _ hj).1

theorem GuardedLabels.support (h : GuardedLabels k B R i τ q G)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hq : FloorSchedule q)
    (hdom : ∀ t ∈ R, t < i → (t,0) ∈ B τ)
    (ha : TerraceReflection k μ B R T) (hi : i ∈ T)
    (hU : CutLaw T i U) (ht : TerminalDefect k μ U τ) :
    FiniteRowPacket k (R ∩ Iio i) τ G := by
  refine ⟨h.finite,fun n t hs => ⟨(h.labels n t hs).2.1,
    (h.labels n t hs).2.2.prefix.mono fun _ hj => ⟨hj.1.1,hj.2⟩⟩,
    (belowIdeal _ _).subset_small (hB.generates τ).small (h.packet_bound _),fun S hS => ?_⟩
  let X := {x | ∃ z ∈ packetIndex G S, x ∈ B (rowArray k z)}
  have he : OnSupport (rowArray k) X τ := by
    apply rowTrace_support hk hp hw hB (hU.on_prefix ht.value)
    intro j hj _ m
    obtain ⟨a,hg⟩ := h.catches hB ht.below hq hdom ha hi j hj
    obtain ⟨n,hn,hw'⟩ := hS (max a m)
    obtain ⟨s,hs,ht'⟩ := hg n (max_le_iff.mp hw').1
    exact ⟨n,(max_le_iff.mp hw').2,(s,n+1),mem_iUnion₂.mpr ⟨n,hn,s,hs,rfl⟩,ht'⟩
  exact hB.compress (rowArray_regular hk) (rowArray_progressive hk hp) he
    (h.packet_bound S) (fun _ hx => hx)

end InfinitaryCombinatorics.PCF
