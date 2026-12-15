import InfinitaryCombinatorics.PCF.MaximumTransfer

/-!
# Two successive receiver gaps are either zero or at least an omega-square block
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
structure JointFloorCuts (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (l α β : Point δ) (V : Ideal (Point δ)) : Prop where
  image : CutLaw (floorImage k B R i) α V
  value : TerminalDefect k μ V τ
  width : Order.cof (Iio α) = ℵ₀
  bounds : l ≤ α ∧ α ≤ β ∧ k α < τ
  left : l = α ∨ omegaSquareStep (k l) ≤ k α
  right : α = β ∨ omegaSquareStep (k α) ≤ k β

theorem GuardedNames.joint (hy : GuardedNames k B R i τ G W y')
    (h : GuardedEdge k B R i τ q G l Z) (hW : GuardedReadout k B R i q G W)
    (hm : LastFloorCut k μ B R i τ β)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hH : H.IsUltrafilterDual) (hs : H.Eventually (packetIndex G univ))
    (ha : ∀ ξ < k l, H.Eventually fun x => ξ < rowArray k x)
    (ht : HasTrueCofinality (frame (rowArray k) H) (length τ)) :
    ∃ α, JointFloorCuts k μ B R i τ l α β (H.pushforward y') := by
  obtain ⟨α,hα,hv,hcf,hl,hb⟩ := hy.site_cut h hW hm hu hk hc hg he hH hs ha ht
  refine ⟨α,hα,hv,hcf,⟨hl,hb,(hg.monotone hb).trans_lt hm.bounds.2⟩,?_,?_⟩
  · rcases hl.eq_or_lt with hl'|hl'
    · exact Or.inl hl'
    have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ _) hα.strict_limit)
    have hsing := hc.singular hg hlim hu (hk α)
    exact Or.inr (ciSup_le (fun m => (hα.terminal_bands hu hk hc hg hsing hv hl' m).le))
  rcases hb.eq_or_lt with hb'|hb'
  · exact Or.inl hb'
  obtain ⟨V,hV,hv'⟩ := hm.attained
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hV.strict_limit)
  have hsing := hc.singular hg hlim hu (hk β)
  have hdef : TerminalDefect k μ V τ := ⟨hm.bounded.1,hm.bounded.2,hv'⟩
  exact Or.inr (ciSup_le (fun m => (hV.terminal_bands hu hk hc hg hsing hdef hb' m).le))

end InfinitaryCombinatorics.PCF
