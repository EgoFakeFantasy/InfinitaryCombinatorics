import InfinitaryCombinatorics.PCF.ReceiverClub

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

theorem CutLaw.enlarge (h : CutLaw C i U) (hs : C ⊆ E) : CutLaw E i U :=
  ⟨h.ultra,U.eventually_mono h.sites (fun _ hj => ⟨hs hj.1,hj.2⟩),h.finalSeg⟩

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
  have hnot := (hU.ultra.eventually_or_eventually_not (P (f d))).resolve_left
    (fun hv => hl.not_ge (he.lower hm hu hk hb hg hc hB (hs i hi)
      ⟨hU.ultra,U.eventually_mono (U.eventually_and hv hU.sites)
        (fun _ hj => ⟨hj.1,hj.2.2⟩),hU.finalSeg⟩ ht))
  refine U.eventually_mono (U.eventually_and (U.eventually_and hU.sites hnot) ho) ?_
  intro j hj
  have hx : AboveTrace k (P d) j := fun V hv =>
    hj.2 V (hv.enlarge (hP.mono (hf d)))
  exact ⟨hj.1.1.1,hj.1.1.2,hj.1.2,hj.2,(h j hj.1.1.1 d).resolve_left (fun hh => hh.2 hx)⟩

end InfinitaryCombinatorics.PCF
