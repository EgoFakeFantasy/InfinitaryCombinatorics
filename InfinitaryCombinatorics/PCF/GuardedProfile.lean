import InfinitaryCombinatorics.PCF.GuardedFubini

/-!
# Reading the same terminal value for all outer tests of maximal packet value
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
theorem GuardedReadout.margin (h : GuardedReadout k B R i q G W)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hq : FloorSchedule q)
    (hRE : R ⊆ E) (htop : PrefixTop k E i τ)
    (hu : H.IsUltrafilterDual) (hs : H.Eventually (packetIndex G univ))
    (ht : HasTrueCofinality (frame (rowArray k) H) (length τ)) :
    HasTrueCofinality (frame (horizontalRow k 0) (H.fubini W)) (length τ) := by
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) (h.join hu).ultra
  obtain ⟨hle,hge⟩ := h.sandwich hk hp hB hq hRE htop hu hs ht hρ
  exact le_antisymm hge hle ▸ hρ

theorem GuardedReadout.profile (h : GuardedReadout k B R i q G W)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hq : FloorSchedule q)
    (hRE : R ⊆ E) (htop : PrefixTop k E i τ)
    (hv : ∀ x, HasTrueCofinality (frame (horizontalRow k 0) (W x)) (length (c x)))
    (hu : H.IsUltrafilterDual) (hs : H.Eventually (packetIndex G univ))
    (ht : HasTrueCofinality (frame (rowArray k) H) (length τ)) :
    HasTrueCofinality (frame c H) (length τ) := by
  have hr (x) : (c x).IsRegular := by
    obtain ⟨ρ,hρ,ht'⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
      (fun t => rowArray_regular hk (t,0)) (h.law x).ultra
    exact unique_tcf _ ht' (hv x) ▸ hρ
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed hr hu
  have hf := fubini_tcf (a := horizontalRow k 0)
    (fun x => rowArray_regular hk (x,0)) (fun x => rowArray_progressive hk hp (x,0))
    W (fun x => (h.law x).ultra) hv hu hρ
  exact unique_tcf _ hf (h.margin hk hp hB hq hRE htop hu hs ht) ▸ hρ

end InfinitaryCombinatorics.PCF
