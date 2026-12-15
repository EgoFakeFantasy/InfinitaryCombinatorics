import InfinitaryCombinatorics.PCF.PacketLawRead

/-!
# Passing a finite run of blocks on the same law

There is no cofinality hypothesis on i. A single earlier marker
from U works throughout the tail of windows for a prescribed block
run. It can depend on the run, unlike U and the windows.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R : Set (Point δ)}

theorem StationaryPackets.exits (h : StationaryPackets k B E S p q ε)
    (hm : μ.IsSingular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hP : TracePlateau k μ B T d) (hs : S 0 ⊆ T)
    (hU : ∀ n, CutLaw (S n) i U) (hi : ε < i) (hχ : (k i).IsSingular)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (a : ℕ) (hb : τ < μ ∨ omegaStep^[a] (k i) < μ)
    (hmiss : ∀ b < a, ∀ t, omegaStep (k t) = omegaStep (omegaStep^[b] (k i)) →
      Order.succ (omegaStep (k t)) ≠ τ) : WindowExits k U i p q τ a := by
  have hu := (hU 0).enlarge hs
  obtain ⟨ρ,hr,hρ⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular hk (t,0)) hu.ultra
  have hτ : τ.IsRegular := unique_tcf _ hρ ht ▸ hr
  have hex := (raw_height_trap hk hp hw hB hu.ultra ht).skew_exclusion hk hw hτ i a hmiss
  have lim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hu.strict_limit)
  by_contra hno
  apply hu.ultra.1.not_eventually_false
  apply U.eventually_mono (U.eventually_and (U.eventually_and (hU 0).sites
    (hu.finalSeg ε hi)) hex)
  rintro j ⟨⟨⟨hj,hji⟩,hl⟩,b,hj'⟩
  apply hno
  refine ⟨max d b,fun n hn => ?_⟩
  obtain ⟨m,hpm,hmq,ν,hle,hν,hy⟩ := h.read hk hp hB hP hs hU
    ⟨h.sub 0 hj,hl⟩ hji ht n ((le_max_left _ _).trans hn)
  refine ⟨m,hpm,hmq,ν,hle,hν,?_⟩
  by_cases hv : ν < μ
  · obtain ⟨t,hf⟩ := hP.rows m ν hv ⟨U,hu.ultra,fun hsmall =>
      (hu.ultra.small_iff_not_eventually _).mp hsmall
        (U.eventually_mono hu.sites fun _ hsite => hsite.1),hν⟩
    change finStep (k t) (m+1) = ν at hf
    have hlo := hu.lower hc hg lim hχ (fun j => finStep_regular (hk j) m)
      (fun _ => lt_finStep_succ _ m) hν
    have hti : k i ≤ k t := le_of_not_gt fun hti =>
      (finStep_lt hti hχ (m+1)).not_ge (hlo.le.trans_eq hf.symm)
    have hb' := hj' (p n) (((le_max_right d b).trans hn).trans (h.rise n))
      m hpm t hti (hf.trans_le hle) (hf.symm ▸ hy)
    exact ((finStep_strictMono_base _).monotone hb').trans_eq hf
  exact (finStep_lt (hb.resolve_left (fun he => hv (hle.trans_lt he))) hm _).le.trans
    (le_of_not_gt hv)

end InfinitaryCombinatorics.PCF
