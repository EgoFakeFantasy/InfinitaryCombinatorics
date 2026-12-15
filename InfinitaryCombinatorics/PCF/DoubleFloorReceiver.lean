import InfinitaryCombinatorics.PCF.HeightAddressCut

/-!
# The driving filter reads the same ordinal through the inner terminal names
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
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
theorem GuardedNames.transfer (hy : GuardedNames k B R i τ G W y')
    (h : GuardedEdge k B R i τ q G l Z) (hW : GuardedReadout k B R i q G W)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hH : H.IsUltrafilterDual) (hs : H.Eventually (packetIndex G univ))
    (ht : HasTrueCofinality (frame (rowArray k) H) (length τ)) :
    HasTrueCofinality (frame (horizontalRow k 0) (H.pushforward y')) (length τ) := by
  obtain ⟨c,hc,hf⟩ := h.test W hW
  have hct := (hf H hH hs ht).2.2
  have hr (x) : (c x).IsRegular := by
    obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
      (fun j => rowArray_regular hk (j,0)) (hW.law x).ultra
    exact unique_tcf _ hρ' (hc x).1 ▸ hρ
  obtain ⟨ν,hν,hν'⟩ := ultra_tcf_indexed (rowArray_regular hk) hH
  have he : H.Eventually fun x => c x = horizontalRow k 0 (y' x) :=
    H.eventually_mono hs fun x hx => unique_tcf _ (hc x).1 (hy.realized _ hx).2.2.2
  apply (readout_tcf_iff y' (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) (fun j => rowArray_progressive hk hp (j,0))
    hH τ).mpr
  exact tcf_of_eventual_eq hr (fun x => rowArray_regular hk (y' x,0))
    hH.1 (unique_tcf _ hν' ht ▸ hν) he hct

theorem GuardedLabels.countable_packet (h : GuardedLabels k B R i τ q G) :
    (packetIndex G univ).Countable := by
  unfold packetIndex
  exact Set.countable_iUnion fun n => Set.countable_iUnion fun _ =>
    ((h.finite n).image _).countable

end InfinitaryCombinatorics.PCF
