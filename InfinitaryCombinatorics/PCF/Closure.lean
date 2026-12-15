import InfinitaryCombinatorics.PCF.LocalScale

/-! Fubini comparison and closed generators. Adapted from
PCFAlephOmega4/PcfProject/PcfIdempotence.lean (Apache-2.0).
Both index types and all scale levels are in the original universe. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I B : Type u} {a : I → Cardinal.{u}} {b : B → Cardinal.{u}}
  {θ : Cardinal.{u}} {U : Ideal B}

/-- Flatten selected rows by simultaneous strict domination. In the
reverse direction take a cofinal rank in every inner scale. -/
theorem fubini_cof (hr : ∀ i, (a i).IsRegular) (hs : ∀ i, #B < a i)
    (D : B → Ideal I) (ht : ∀ j, HasTrueCofinality (frame a (D j)) (length (b j))) :
    CofBelow a (U.fubini D) θ ↔ CofBelow b U θ := by
  classical
  let s (j : B) := Classical.choice (ht j).hasScaleWitness
  choose flat hflat using fun g : Section b =>
    section_bound hr hs (fun j => (s j).seq (g j))
  have hf (g : Section b) (j : B) : (frame a (D j)).eventuallyLe ((s j).seq (g j)) (flat g) :=
    (D j).eventually_of_forall fun i => (hflat g j i).le
  choose rank hRank using fun f : Section a => fun j => (s j).cofinal f
  let r : Section a → Section b := rank
  constructor
  · rintro ⟨F, hF, hc⟩
    refine ⟨r '' F, mk_image_le.trans_lt hF, fun g => ?_⟩
    obtain ⟨x, hx⟩ := hc (flat g)
    refine ⟨⟨r x.val, mem_image_of_mem _ x.property⟩, ?_⟩
    apply U.eventually_mono (Ideal.fubini_eventually_iff U D _ |>.mp hx)
    intro j hj
    change Section b at g
    change g j ≤ r x.val j
    exact le_of_not_gt fun h => (s j).not_eventuallyLe_of_lt h
      ((frame a (D j)).eventuallyLe_trans (hf g j)
        ((frame a (D j)).eventuallyLe_trans hj (hRank x.val j)))
  · rintro ⟨F, hF, hc⟩
    refine ⟨flat '' F, mk_image_le.trans_lt hF, fun f => ?_⟩
    obtain ⟨x, hx⟩ := hc (r f)
    refine ⟨⟨flat x.val, mem_image_of_mem _ x.property⟩, ?_⟩
    change U.Eventually (fun j => (frame a (D j)).eventuallyLe f (flat x.val))
    apply U.eventually_mono hx
    intro j hj
    have hle : (frame a (D j)).eventuallyLe ((s j).seq (r f j)) ((s j).seq (x.val j)) := by
      rcases (show r f j ≤ x.val j from hj).eq_or_lt with h | h
      · rw [h]
        exact (frame a (D j)).eventuallyLe_refl _
      · exact (s j).eventuallyLe_of_lt h
    exact (frame a (D j)).eventuallyLe_trans (hRank f j)
      ((frame a (D j)).eventuallyLe_trans hle (hf x.val j))

theorem fubini_tcf (hr : ∀ i, (a i).IsRegular) (hs : ∀ i, #B < a i)
    (D : B → Ideal I) (hD : ∀ j, (D j).IsUltrafilterDual)
    (ht : ∀ j, HasTrueCofinality (frame a (D j)) (length (b j)))
    (hu : U.IsUltrafilterDual) (h : HasTrueCofinality (frame b U) (length θ)) :
    HasTrueCofinality (frame a (U.fubini D)) (length θ) := by
  obtain ⟨μ, _, hm⟩ := ultra_tcf_indexed hr (hu.fubini D hD)
  have cmp (κ) : μ < κ ↔ θ < κ :=
    (cofBelow_iff a hm κ).symm.trans ((fubini_cof hr hs D ht).trans (cofBelow_iff b h κ))
  have he : μ = θ := le_antisymm (le_of_not_gt fun hlt => lt_irrefl μ ((cmp μ).mpr hlt))
    (le_of_not_gt fun hlt => lt_irrefl θ ((cmp θ).mp hlt))
  exact he ▸ hm

theorem possible_of_possible (hr : ∀ i, (a i).IsRegular) (hs : ∀ i, #B < a i)
    (hb : ∀ j, Possible a (b j)) (h : Possible b θ) : Possible a θ := by
  choose D hD ht using fun j => (hb j).2
  obtain ⟨hθ, U, hu, hU⟩ := h
  exact ⟨hθ, U.fubini D, hu.fubini D hD, fubini_tcf hr hs D hD ht hu hU⟩

/-- PCF of a support, computed on the original product. -/
def OnSupport (a : I → Cardinal.{u}) (S : Set I) (θ : Cardinal.{u}) : Prop :=
  ∃ U : Ideal I, U.IsUltrafilterDual ∧ ¬ U.Small (· ∈ S) ∧
    HasTrueCofinality (frame a U) (length θ)

def pcfClosure (a : I → Cardinal.{u}) (S : Set I) : Set I :=
  {i | OnSupport a S (a i)}

variable {S T : Set I}
theorem OnSupport.mono (h : OnSupport a S θ) (hst : S ⊆ T) : OnSupport a T θ := by
  obtain ⟨U, hu, hn, ht⟩ := h
  exact ⟨U, hu, fun h' => hn (U.subset_small h' hst), ht⟩

variable (hr : ∀ i, (a i).IsRegular)
include hr

theorem subset_pcfClosure (S : Set I) : S ⊆ pcfClosure a S :=
  fun i hi => ⟨_, Ideal.excludePoint_isUltrafilterDual i, fun h => h hi, principal_tcf a hr i⟩

variable (hp : ∀ i, #I < a i)
include hp

theorem onSupport_closure : OnSupport a (pcfClosure a S) θ ↔ OnSupport a S θ := by
  classical
  refine ⟨?_, fun h => h.mono (subset_pcfClosure hr S)⟩
  rintro ⟨U, hu, hn, ht⟩
  have step (i : I) : ∃ D : Ideal I, D.IsUltrafilterDual ∧
      HasTrueCofinality (frame a D) (length (a i)) ∧ (i ∈ pcfClosure a S → ¬ D.Small (· ∈ S)) := by
    by_cases h : i ∈ pcfClosure a S
    · obtain ⟨D, hd, hS, hD⟩ := h
      exact ⟨D, hd, hD, fun _ => hS⟩
    · exact ⟨_, Ideal.excludePoint_isUltrafilterDual i, principal_tcf a hr i,
        fun hi => (h hi).elim⟩
  choose D hD hd hS using step
  exact ⟨_, hu.fubini D hD, fun h => hn (U.subset_small h fun i hi => hS i hi),
    fubini_tcf hr hp D hD hd hu ht⟩

theorem pcfClosure_idem (S : Set I) : pcfClosure a (pcfClosure a S) = pcfClosure a S :=
  Set.ext fun _ => onSupport_closure hr hp

theorem small_closure :
    (belowIdeal a θ).Small (· ∈ (pcfClosure a S)) ↔ (belowIdeal a θ).Small (· ∈ S) := by
  refine ⟨fun h => (belowIdeal a θ).subset_small h (subset_pcfClosure hr S), ?_⟩
  intro h U hu hn
  obtain ⟨μ, _, ht⟩ := ultra_tcf_indexed hr hu
  obtain ⟨V, hv, hnV, htV⟩ := (onSupport_closure hr hp (θ := μ) (S := S)).mp ⟨U, hu, hn, ht⟩
  exact (cofBelow_iff a ht _).mpr ((cofBelow_iff a htV _).mp (h V hv hnV))

theorem closed_generator (h : Generates a θ S) : Generates a θ (pcfClosure a S) := by
  have hs : (belowIdeal a (Order.succ θ)).Small (· ∈ (pcfClosure a S)) := by
    apply (small_closure hr hp).mpr
    apply (h S).mpr
    rw [diff_self]
    exact (belowIdeal a θ).empty_small
  intro T
  refine ⟨fun ht => (belowIdeal a θ).subset_small ((h T).mp ht)
    (diff_subset_diff_right (subset_pcfClosure hr S)), fun ht => ?_⟩
  exact (belowIdeal a (Order.succ θ)).subset_small
    ((belowIdeal a _).union_small (below_mono a (Order.le_succ _) _ ht) hs)
    fun i hi => or_iff_not_imp_right.mpr fun hn => ⟨hi, hn⟩

end InfinitaryCombinatorics.PCF
