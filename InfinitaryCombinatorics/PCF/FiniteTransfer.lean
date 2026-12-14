import InfinitaryCombinatorics.PCF.SimultaneousCuts

/-!
# Exact finite successor spectra on a single club

Gitik, Schindler and Shelah, Sh:805, Theorem 2.8. We only need
a lower bound on the global pseudopower and upper bounds at the
large singular cuts. We do not suppose the whole original set of
factors equals its PCF closure. On the final club each list is
strictly increasing, so it enumerates the stated set without
repetition.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ δ : Cardinal.{u}} {n : ℕ}
  {k : Point δ → Cardinal.{u}} {B : I → Set I}
  {g : Fin n → I} {r : Fin n → Point δ → I}

/-- Once aligned, even thinning the club to an arbitrary cofinal
subset leaves the exact high spectrum of each row unchanged. -/
theorem SuccessorProbes.exact_of_aligned (p : SuccessorProbes a μ k g r)
    (hm : μ.IsSingular) (hg : StrictMono k) (hb : ∀ i, k i < μ)
    (ht : ∀ ξ < μ, ∃ i, ξ < k i) (h : SmoothOn a a B)
    {C : Set (Point δ)} (hC : IsCofinal C)
    (he : ∀ i ∈ C, δ < k i ∧ (k i).IsSingular ∧ ∀ j, r j i ∈ generatorBand B g j)
    (j : Fin n) :
    StrictMono (fun i : C => finStep (k i.val) (j.val+1)) ∧
      {τ | μ ≤ τ ∧ Possible (fun i : C => finStep (k i.val) (j.val+1)) τ} =
        {finStep μ (j.val+1)} := by
  have hp (z) := p.size.trans_lt (p.large z)
  have eq (i) (hi : i ∈ C) : a (r j i) = finStep (k i) (j.val+1) := by
    rw [p.row,max_eq_right (he i hi).1.le]
  have eq' : (fun i : C => finStep (k i.val) (j.val+1)) =
      (fun i : C => (a ∘ r j) i.val) := funext fun i => (eq i.val i.property).symm
  have hs : r j '' C ⊆ generatorBand B g j := image_subset_iff.mpr fun i hi => (he i hi).2.2 j
  have hiff (τ) : Possible (fun i : C => finStep (k i.val) (j.val+1)) τ ↔
      OnSupport a (r j '' C) τ := by
    rw [eq',possible_restrict_iff (a := a ∘ r j) (fun _ => p.reg _),
      onSupport_image_local (r j) p.reg C
        (fun i _ => ((mk_set_le C).trans_eq (mk_ord_toType _)).trans_lt (p.large _))]
  constructor
  · intro i l hil
    exact (finStep_lt (hg (show i.val < l.val from hil)) (he l.val l.property).2.1 _).trans
      (lt_finStep_succ _ _)
  have hub {τ} (ht' : μ < τ) (hw : OnSupport a (r j '' C) τ) :=
    generatorBand_only p.reg hp h p.top hs ht' hw
  ext τ
  constructor
  · rintro ⟨hl,hw⟩
    have ht' : μ < τ := hl.lt_of_ne fun heq => hm.2 ((heq.symm ▸ hw.1 : μ.IsRegular).cof_ord)
    exact hub ht' ((hiff τ).mp hw)
  · rintro (rfl : τ = finStep μ (j.val+1))
    refine ⟨(lt_finStep_succ _ _).le,(hiff _).mpr ?_⟩
    have hcof (ξ) (hξ : ξ < μ) : ∃ z ∈ r j '' C, ξ < a z ∧ a z < μ := by
      obtain ⟨i,hi⟩ := ht _ hξ
      obtain ⟨l,hl,hil⟩ := hC i
      refine ⟨_,mem_image_of_mem (r j) hl,?_⟩
      rw [eq l hl]
      exact ⟨(hi.trans_le (hg.monotone hil)).trans (lt_finStep_succ _ _),finStep_lt (hb _) hm _⟩
    obtain ⟨ν,hν,_,hs'⟩ := cofinal_support_pp hm p.reg hcof
    exact (hub (Order.succ_le_iff.mp hν) hs') ▸ hs'

/-- One club, simultaneously exact for all successor heights, with
one-sided pseudopower bounds and stability under further cofinal thinning. -/
theorem finite_successor_club (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    {k : Point μ.ord.cof → Cardinal.{u}} (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < μ) (ht : ∀ ξ < μ, ∃ i, ξ < k i)
    (hp : finStep μ n ≤ pseudopower μ)
    (hpp : ∀ i, μ.ord.cof < k i → (k i).IsSingular → pseudopower (k i) ≤ finStep (k i) n) :
    ∃ C : Set (Point μ.ord.cof), IsClub C ∧
      ∀ D ⊆ C, IsCofinal D → ∀ j : Fin n,
        StrictMono (fun i : D => finStep (k i.val) (j.val+1)) ∧
          {τ | μ ≤ τ ∧ Possible (fun i : D => finStep (k i.val) (j.val+1)) τ} =
            {finStep μ (j.val+1)} := by
  have hd := isRegular_cof (isSuccLimit_ord hm.aleph0_le)
  obtain ⟨I,a,g,r,p⟩ := finite_successor_probes hm rfl k hp
  obtain ⟨B,h,hcl⟩ := closed_smooth_generators p.reg (fun z => p.size.trans_lt (p.large z))
  obtain ⟨C,hC,he⟩ := p.aligned_club hd hu hm.cof_ord_lt hm hg hc hb ht hpp h hcl
  exact ⟨C,hC,fun _ hsub hd' => p.exact_of_aligned hm hg hb ht h hd'
    (fun i hi => he i (hsub hi))⟩

/-- Gitik–Schindler–Shelah, Theorem 2.8. The set on the left is
the spectrum of the j-th successor row with all cardinals below μ
removed. Its enumeration on C has no repeated coordinates. -/
theorem gitik_schindler_shelah_2_8 (hm : μ.IsSingular) (hu : ℵ₀ < μ.ord.cof)
    {k : Point μ.ord.cof → Cardinal.{u}} (hg : StrictMono k) (hc : ContinuousBelow k)
    (hb : ∀ i, k i < μ) (ht : ∀ ξ < μ, ∃ i, ξ < k i)
    (_hn : 1 ≤ n) (hp : pseudopower μ = finStep μ n)
    (hpp : ∀ i, pseudopower (k i) = finStep (k i) n) :
    ∃ C : Set (Point μ.ord.cof), IsClub C ∧
      ∀ j, 1 ≤ j → j ≤ n →
        StrictMono (fun i : C => finStep (k i.val) j) ∧
          {τ | μ ≤ τ ∧ Possible (fun i : C => finStep (k i.val) j) τ} = {finStep μ j} := by
  obtain ⟨C,hC,he⟩ := finite_successor_club hm hu hg hc hb ht hp.ge (fun i _ _ => (hpp i).le)
  refine ⟨C,hC,fun j hj hle => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  exact he C (Subset.refl _) hC.isCofinal ⟨j,hle⟩

end InfinitaryCombinatorics.PCF
