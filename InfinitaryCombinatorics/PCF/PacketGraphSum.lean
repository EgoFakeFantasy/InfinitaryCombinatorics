import InfinitaryCombinatorics.PCF.GraphSum
import InfinitaryCombinatorics.PCF.FinitePacketMap

/-!
# Countably many graphs over the very same horizontal witness

The entries of a finite-row packet live on a countable support
regardless of the number of horizontal sites. Localization thus
gives countably many height functions; the ideal on the sites need
not be countably supported. Compare Sh:805, Theorem 2.7.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {H : I → Set ℕ} {g : I → ℕ} {f : X → I → ℕ} {V : Ideal X} {b : X → Cardinal.{u}}

/-- Countably many height graphs. Each graph is evaluated modulo
the given U; only the choice among the graphs uses V. -/
structure PacketGraphSum (k : I → Cardinal.{u}) (F : ℕ → Set I) (p : I → ℕ → I)
    (U : Ideal I) (H : I → Set ℕ) (g : I → ℕ) (τ : Cardinal.{u})
    (f : X → I → ℕ) (V : Ideal X) (b : X → Cardinal.{u}) : Prop where
  small : #X ≤ ℵ₀
  ultra : V.IsUltrafilterDual
  entry : ∀ x, g ≤ f x ∧ U.Eventually fun i =>
    f x i ∈ H i ∧ p i (f x i) ∈ F (f x i)
  graph : ∀ x, (b x).IsRegular ∧ HasTrueCofinality (frame (rowArray k)
    (U.pushforward fun i => packetCoord p i (f x i))) (length (b x))
  outer : HasTrueCofinality (frame b V) (length τ)
  total : HasTrueCofinality (frame (rowArray k) (heightSum U (packetCoord p) f V)) (length τ)

/-- The thinning and lower threshold are given after the choice of
the horizontal ultrafilter. The number of sites may be uncountable. -/
theorem FinitePacketMap.graph_sum (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hh : U.Eventually fun i => IsCofinal (H i)) (g : I → ℕ) :
    ∃ (X : Type u) (f : X → I → ℕ) (V : Ideal X) (b : X → Cardinal.{u}),
      PacketGraphSum k F p U H g τ f V b := by
  have hpr := rowArray_progressive hk hp
  have hhigh (z : I × ℕ) : ℵ₀ < rowArray k z := by
    rcases z with ⟨i,_|n⟩
    · exact (hk i).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hk i).trans_lt (lt_finStep_succ _ n)
  let J (i : I) := {n ∈ H i | p i n ∈ F n}
  have he := h.eventually hk hp hB hu hc ht
  have htail : U.Eventually fun i =>
      IsCofinal {n ∈ J i | packetCoord p i n ∈ packetIndex F univ ∩ B τ} := by
    apply U.eventually_mono (U.eventually_and hh he)
    rintro i ⟨hi,m,hm⟩ t
    obtain ⟨n,hn,ht'⟩ := hi (max t m)
    obtain ⟨h₁,h₂,_⟩ := hm n ((le_max_right _ _).trans ht')
    exact ⟨n,⟨⟨hn,h₁⟩,mem_iUnion₂.mpr ⟨n,mem_univ _,_,h₁,rfl⟩,h₂⟩,
      (le_max_left _ _).trans ht'⟩
  have hl (ν) (hv : ν < τ) : U.Eventually fun i =>
      ∃ m : ℕ, ∀ n ≥ m, n ∈ J i → packetCoord p i n ∉ B ν := by
    apply U.eventually_mono (rowTail_avoids (r := packetCoord p) hk hp hw hB hu ht
      (U.eventually_mono he (by
        rintro i ⟨m,hm⟩
        exact ⟨m,fun n hn => (hm n hn).2.2⟩)) hv)
    rintro i ⟨m,hm⟩
    exact ⟨m,fun n hn _ => hm n hn⟩
  obtain ⟨Y,hY,t,D,a,hd,hg,ha,hc',hf⟩ := heightSum_of_generator_limit le_rfl
    (le_aleph0_iff_set_countable.mpr (packetIndex_countable h.finite univ))
    (rowArray_regular hk) hhigh hpr hB hu htail hl g
  exact ⟨Y,t,D,a,hY,hd,fun y => ⟨(hg y).1,U.eventually_mono (hg y).2 fun _ hx => hx.1⟩,
    ha,hc',hf⟩

end InfinitaryCombinatorics.PCF
