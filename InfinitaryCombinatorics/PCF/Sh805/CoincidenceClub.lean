import InfinitaryCombinatorics.PCF.Sh805.DoubleEdgeClub

/-!
# An undershooting law concentrates on pointwise overshoots

If many sites admitted a realizing inner law, their Fubini sum
along the original law would realize the same low value on the
fixed plateau. Principal padding off the large set does not change
the input factors.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

theorem TracePlateau.overshoot (h : TracePlateau k μ B E d)
    (hm : μ.IsSingular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hB : JechSystem (rowArray k) B) (hi : Order.IsSuccLimit i)
    (hs : ∀ j ∈ C, Order.IsSuccLimit j)
    (hU : CutLaw C i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hl : τ < horizontalRow k 0 i) : U.Eventually (AboveTrace k E) := by
  have h0 (j) := (hu.trans (hk j)).le
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular h0 (j,0)
  have hp (j) := (mk_ord_toType δ).trans_lt ((hk j).trans (base_lt_horizontalRow k 0 j))
  let S (j) := j ∈ C ∧ ¬ AboveTrace k E j
  have hchoose (j) : ∃ V : Ideal (Point δ), V.IsUltrafilterDual ∧
      HasTrueCofinality (frame (horizontalRow k 0) V) (length (horizontalRow k 0 j)) ∧
      (S j → CutLaw E j V) := by
    by_cases hj : S j
    · have hx := hj.2
      unfold AboveTrace at hx
      push Not at hx
      obtain ⟨V,ht',ν,hν,hlo⟩ := hx
      have he := le_antisymm hlo (h.lower hm hu hk hb hg hc hB (hs j hj.1) ht' hν)
      exact ⟨V,ht'.ultra,he ▸ hν,fun _ => ht'⟩
    exact ⟨Ideal.excludePoint j,Ideal.excludePoint_isUltrafilterDual _,principal_tcf _ hr j,
      fun h' => (hj h').elim⟩
  choose V hV ht' hx using hchoose
  apply (hU.ultra.eventually_or_eventually_not _).resolve_right
  intro hn
  have hS := U.eventually_and hU.sites hn
  have hsum : CutLaw E i (U.fubini V) := by
    refine ⟨hU.ultra.fubini V hV,U.eventually_mono hS ?_,fun t ht0 =>
      U.eventually_mono (U.eventually_and hS (hU.finalSeg _ ht0)) ?_⟩
    · exact fun j hj => (V j).eventually_mono (hx j ⟨hj.1.1,hj.2⟩).sites
        fun _ hy => ⟨hy.1,mem_Iio.mpr ((mem_Iio.mp hy.2).trans (mem_Iio.mp hj.1.2))⟩
    exact fun j hj => (hx j ⟨hj.1.1.1,hj.1.2⟩).finalSeg t hj.2
  exact hl.not_ge (h.lower hm hu hk hb hg hc hB hi hsum (fubini_tcf hr hp V hV ht' hU.ultra ht))

end InfinitaryCombinatorics.PCF

/-!
# From one actual terminal law to systems of escaping laws

The overshooting case stays at the same cut. In the undershooting
case the receiving cuts are large for the original ultrafilter.
The larger level used to receive them is selected before that law.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

variable {f : ℕ → ℕ}

theorem TailJumpSystem.weaken (h : TailJumpSystem k E i e)
    (hs : E ⊆ C) (he : d ≤ e) : TailJumpSystem k C i d := by
  obtain ⟨A,hA,ht⟩ := h
  refine ⟨A,fun n => ?_,fun V hv hl => ⟨(ht V hv hl).1.enlarge hs,(ht V hv hl).2⟩⟩
  obtain ⟨hcut,m,hm,hv⟩ := hA n
  exact ⟨hcut.enlarge hs,m,(max_le_max he le_rfl).trans hm,hv⟩

theorem ReceiverTests.same_cut (h : ReceiverTests k B P r f D)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hc : TraceTerrace k μ B C P r)
    (hD : D ⊆ C) (hi : i ∈ D) (hu : CutLaw D i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hgt : horizontalRow k 0 i < τ) :
    ∃ a : ℕ, ∀ d ≥ a, TailJumpSystem k (P (f d)) i (r (f d)) := by
  have hx : ∃ j ∈ D, j < i ∧ (j,0) ∉ B (horizontalRow k 0 i) := by
    by_contra hn
    exact hgt.not_ge (terminal_le_of_mem hk hp hB hu.ultra ht
      (U.eventually_mono hu.sites (fun j hj => Classical.byContradiction fun hm =>
        hn ⟨j,hj.1,hj.2,hm⟩)))
  obtain ⟨j,hj,hji,hbad⟩ := hx
  obtain ⟨a,ha⟩ := hc.cover j (hD hj)
  exact ⟨a,fun d hd => (h i hi d).resolve_left fun hh =>
    hbad (hh.1 j ⟨hc.mono hd ha,hj⟩ hji)⟩

theorem ReceiverTests.lower_sites (h : ReceiverTests k B P r f D)
    (hm : μ.IsSingular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hB : JechSystem (rowArray k) B) (hP : TraceTerrace k μ B C P r)
    (hf : ∀ d, d ≤ f d) (hs : ∀ j ∈ D, Order.IsSuccLimit j)
    (hi : i ∈ D) (hU : CutLaw D i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hl : τ < horizontalRow k 0 i) (d : ℕ) :
    U.Eventually fun j => j ∈ D ∧ j < i ∧ j ∉ P (f d) ∧
      AboveTrace k (P (f d)) j ∧ TailJumpSystem k (P (f d)) j (r (f d)) := by
  have he := hP.level (f d)
  have ho := he.overshoot hm hu hk hb hg hc hB (hs i hi) hs hU ht hl
  have hnot := (hU.ultra.eventually_or_eventually_not (· ∈ (P (f d)))).resolve_left
    (fun hv => hl.not_ge (he.lower hm hu hk hb hg hc hB (hs i hi)
      ⟨hU.ultra,U.eventually_mono (U.eventually_and hv hU.sites)
        (fun _ hj => ⟨hj.1,hj.2.2⟩),hU.finalSeg⟩ ht))
  refine U.eventually_mono (U.eventually_and (U.eventually_and hU.sites hnot) ho) ?_
  intro j hj
  have hx : AboveTrace k (P d) j := fun V hv =>
    hj.2 V (hv.enlarge (hP.mono (hf d)))
  exact ⟨hj.1.1.1,hj.1.1.2,hj.1.2,hj.2,(h j hj.1.1.1 d).resolve_left (fun hh => hh.2 hx)⟩

end InfinitaryCombinatorics.PCF

/-!
# A single refinement for all original tail laws

Both traces and the threshold map are fixed before choosing any
tail law on the refined club. The level traces come from the
ambient club, not necessarily from its final refinement.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

variable {f : ℕ → ℕ}

def LinkedReceivers (k : Point δ → Cardinal.{u}) (D : Set (Point δ))
    (P : ℕ → Set (Point δ)) (r f : ℕ → ℕ)
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop :=
  (horizontalRow k 0 i < τ → ∃ a : ℕ, ∀ d ≥ a, TailJumpSystem k (P (f d)) i (r (f d))) ∧
  (τ < horizontalRow k 0 i → ∀ d, U.Eventually fun j => j ∈ D ∧ j < i ∧ j ∉ P (f d) ∧
    AboveTrace k (P (f d)) j ∧ TailJumpSystem k (P (f d)) j (r (f d)))

theorem ReceiverData.linked (h : ReceiverData k μ C D B P r f)
    (hm : μ.IsSingular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ D) (hU : CutLaw D i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    LinkedReceivers k D P r f i U τ :=
  ⟨h.tests.same_cut (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) h.system h.levels h.sub hi hU ht,
    fun hl => h.tests.lower_sites hm hu hk hb hg hc h.system h.levels
      h.enlarged h.limits hi hU ht hl⟩

end InfinitaryCombinatorics.PCF

/-!
# Tying both signs of a missing terminal value to actual high jumps

A structural consequence of failure of Gitik–Schindler–Shelah,
Sh:805, Theorem 2.7. An overshoot entails high values at the
same cut. An undershoot sees them at earlier sites on the
original law. No assertion identifies a high value with the
missing one or places the high value below the ambient singular.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

theorem FiniteRowClub.stationary_linked_receivers (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ C ⊆ A, ∃ D B P r f, ReceiverData k μ C D B P r f ∧
      PcfProject.Stationary {i ∈ D | (k i).IsSingular ∧
        ∃ S ⊆ D, IsClub S ∧ i ∈ StrictLimitPoints S ∧
        ∃ τ < μ, τ ∉ range (horizontalRow k 0) ∧ k i < τ ∧
        (∀ ν < τ, OnSupport (horizontalRow k 0) S ν → ν ∈ range (horizontalRow k 0)) ∧
        ∃ U, CutLaw S i U ∧
          HasTrueCofinality (frame (horizontalRow k 0) U) (length τ) ∧
          LinkedReceivers k D P r f i U τ ∧
          (τ ≤ omegaStep (omegaStep (k i)) → ∃ X g, MaximalEdgeAt k S X i g τ ∧
            U.Eventually (· ∈ X) ∧ ExactTerminalAt k X i τ) ∧
          (horizontalRow k 0 i < τ ∨
            ∃ m, τ = finStep (k i) (m+1) ∧ TerminalStair k S i U m)} := by
  obtain ⟨C,hC,D,B,P,r,f,h⟩ := hf.receiver_data hm hd hu hk hb hg hc hw hA
  obtain ⟨Q,hQ,_,_,hst⟩ :=
    hf.stationary_slab_edge_of_failure hm hd hu hk hb hg hc he hw hbad h.club
  refine ⟨C,hC,D,B,P,r,f,h,stationary_mono ?_ hst⟩
  rintro i ⟨hi,hs,S,hsub,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,_,hedge,_,_,hcase⟩
  have hiD := strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed
    (strictLimitPoints_mono hQ hi)
  exact ⟨hiD,hs,S,hsub.trans hQ,hS,hx,τ,ht,hn,hlt,hmin,U,hU,hτ,
    h.linked hm hu hk hb hg hc hiD (hU.enlarge (hsub.trans hQ)) hτ,hedge,hcase⟩

end InfinitaryCombinatorics.PCF
