import InfinitaryCombinatorics.PCF.GuardedWitnesses

/-!
# The complete Fubini margin dominates the packet, without a common low cover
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
theorem GuardedReadout.reflect (h : GuardedReadout k B R i q G W)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hq : FloorSchedule q)
    (hs : H.Eventually (packetIndex G univ))
    (he : (H.fubini W).Eventually fun t => (t,0) ∈ B ν) : H.Eventually (B ν) := by
  apply H.eventually_mono (H.eventually_and hs ((Ideal.fubini_eventually_iff H W _).mp he))
  rintro x ⟨hx,hw⟩
  obtain ⟨n,_,s,hs',rfl⟩ := mem_iUnion₂.mp hx
  obtain ⟨hv,ht⟩ := h.entry n s hs'
  have ha : (W (s,n+1)).Eventually fun j => (j,n+1) ∈ B ν :=
    (W _).eventually_mono ((W _).eventually_and hv.sites hw)
      fun t hy => hB.transitive _ (t,0) hy.2 (hy.1.1.2 _ (hq.1 n))
  have hz := hv.ultra.pushforward (fun j => (j,n+1))
  apply ((hB.closed _).subset : pcfClosure (rowArray k) (B ν) ⊆ _)
  exact ⟨_,hz,fun hh => (hz.small_iff_not_eventually _).mp hh ha,
    (raw_height_iff hk hp hv.ultra (fun _ => n) _).mpr ht⟩

theorem GuardedReadout.sandwich (h : GuardedReadout k B R i q G W)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hq : FloorSchedule q)
    (hRE : R ⊆ E) (htop : PrefixTop k E i τ)
    (hu : H.IsUltrafilterDual) (hs : H.Eventually (packetIndex G univ))
    (ht : HasTrueCofinality (frame (rowArray k) H) (length γ))
    (hv : HasTrueCofinality (frame (horizontalRow k 0) (H.fubini W)) (length ν)) :
    γ ≤ ν ∧ ν ≤ τ :=
  ⟨hB.tcf_le_of_mem hu ht (h.reflect hk hp hB hq hs
    (terminal_generator_large hk hp hB (h.join hu).ultra hv)),
    htop.2 _ (((h.join hu).enlarge hRE).on_prefix hv)⟩

end InfinitaryCombinatorics.PCF
