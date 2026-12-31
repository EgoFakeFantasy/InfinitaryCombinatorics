import InfinitaryCombinatorics.PCF.SpectralEscape

/-!
# Closing a family under the full spectral incidence relation

It suffices to control one enlargement by the selected rows. Even the
cuts on which one tests this enlargement can be chosen independently
of the rows. The least stable hull then preserves **all** threshold
ideals. The proof descends in the maximum cofinality of the residual
support; no closure of the ideal under infinite unions is used.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} {X : Type v} {a : I → Cardinal.{u}}
    {b : X → Cardinal.{u}} {B : X → Set I} {S T : Set I} {τ : Cardinal.{u}}

/-- Enlarge a support by the chosen generators for all its spectral labels. -/
def spectralExpansion (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (B : X → Set I) (S : Set I) : Set I :=
  {i | ∃ x, OnSupport a S (b x) ∧ i ∈ B x}

/-- The intersection of all supports above S stable under the enlargement. -/
def spectralHull (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (B : X → Set I) (S : Set I) : Set I :=
  {i | ∀ T, S ⊆ T → spectralExpansion a b B T ⊆ T → i ∈ T}

theorem subset_spectralHull : S ⊆ spectralHull a b B S :=
  fun _ hi _ h _ => h hi

theorem spectralHull_least (hst : S ⊆ T) (ht : spectralExpansion a b B T ⊆ T) :
    spectralHull a b B S ⊆ T :=
  fun _ hi => hi _ hst ht

theorem spectralHull_stable :
    spectralExpansion a b B (spectralHull a b B S) ⊆ spectralHull a b B S := by
  rintro i ⟨x,hx,hi⟩ T hst ht
  exact ht ⟨x,hx.mono (spectralHull_least hst ht),hi⟩

theorem spectralHull_nested {x : X} (hx : OnSupport a (spectralHull a b B S) (b x)) :
    spectralHull a b B (B x) ⊆ spectralHull a b B S :=
  spectralHull_least (fun _ hi => spectralHull_stable ⟨x,hx,hi⟩) spectralHull_stable

/-- A single test support at each level. No nesting is required of
these test supports and no relation to B is imposed except the bound. -/
def SpectralExpansionBound (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (B : X → Set I) : Prop :=
  ∀ τ, Possible a τ → ∃ T, Generates a τ T ∧
    (belowIdeal a (Order.succ τ)).Small (· ∈ (spectralExpansion a b B T))

/-- Split off a generator. Its first-step excess and the old residue
outside it suffice for every iteration of the enlargement. -/
theorem spectralHull_split (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (B : X → Set I) (S T : Set I) :
    spectralHull a b B S ⊆ T ∪ spectralHull a b B ((S ∪ spectralExpansion a b B T) \ T) := by
  let R := (S ∪ spectralExpansion a b B T) \ T
  apply spectralHull_least
  · intro i hi
    exact or_iff_not_imp_left.mpr fun hn => subset_spectralHull ⟨Or.inl hi,hn⟩
  rintro i ⟨x,⟨U,hu,hn,ht⟩,hi⟩
  by_cases h : U.Small (· ∈ T)
  · have hp : ¬ U.Small (· ∈ (spectralHull a b B R)) := fun hs => hn (U.union_small h hs)
    exact Or.inr (spectralHull_stable ⟨x,⟨U,hu,hp,ht⟩,hi⟩)
  exact or_iff_not_imp_left.mpr fun he =>
    subset_spectralHull ⟨Or.inr ⟨x,⟨U,hu,h,ht⟩,hi⟩,he⟩

theorem spectralExpansion_empty : spectralExpansion a b B ∅ ⊆ (∅ : Set I) := by
  rintro i ⟨x, ⟨U, _, hu, _⟩, _⟩
  exact (hu U.empty_small).elim

/-- 在支撑谱的最大值 μ 处取生成元 T，容许混入一个低于 μ⁺ 的误差 H。
从 S ∪ H 扣除 T 后，余部低于 μ，可直接降阶。闭包、固定路径和
逐点选择的路径都用这次归纳，不要求 F 保持并集或单调。 -/
theorem small_of_generator_split {F : Set I → Set I}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (empty : F ∅ ⊆ ∅)
    (cut : ∀ μ, Possible a μ → ∃ T H : Set I, Generates a μ T ∧
      (belowIdeal a (Order.succ μ)).Small (· ∈ H) ∧
      ∀ S, F S ⊆ T ∪ F ((S ∪ H) \ T))
    (hs : (belowIdeal a τ).Small (· ∈ S)) :
    (belowIdeal a τ).Small (· ∈ F S) := by
  induction τ using (wellFounded_lt : WellFounded (α := Cardinal.{u}) (· < ·)).induction
      generalizing S with
  | h τ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact (belowIdeal a τ).subset_small (belowIdeal a τ).empty_small empty
    obtain ⟨μ,hm,hmax,_⟩ := support_maximum hr hp hn
    have hlt := (below_iff_onSupport hr).mp hs μ hm
    have hμ : Possible a μ := by
      have hreg := ((possible_restrict_iff hr S).mpr hm).1
      obtain ⟨U,hu,_,hc⟩ := hm
      exact ⟨hreg,U,hu,hc⟩
    obtain ⟨T, H, ht, hex, split⟩ := cut μ hμ
    have hs' : (belowIdeal a (Order.succ μ)).Small (· ∈ S) :=
      (below_iff_onSupport hr).mpr fun ν hv => Order.lt_succ_iff.mpr (hmax ν hv)
    have hrest := ih μ hlt ((ht (S ∪ H)).mp
      ((belowIdeal a _).union_small hs' hex))
    exact (belowIdeal a _).subset_small
      ((belowIdeal a _).union_small
        (below_mono a (Order.succ_le_iff.mpr hlt) _ ht.small)
        (below_mono a hlt.le _ hrest)) (split S)

/-- In particular, the minimum stable hull preserves every smallness
threshold. Neither the labels nor the collection of their incidences
are assumed to be progressive. -/
theorem SpectralExpansionBound.hull_small (h : SpectralExpansionBound a b B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : (belowIdeal a τ).Small (· ∈ S)) :
    (belowIdeal a τ).Small (· ∈ (spectralHull a b B S)) := by
  refine small_of_generator_split (F := spectralHull a b B) hr hp
    (spectralHull_least Subset.rfl spectralExpansion_empty) ?_ hs
  intro μ hμ
  obtain ⟨T, ht, hex⟩ := h μ hμ
  exact ⟨T, _, ht, hex, fun S => spectralHull_split a b B S T⟩

/-- The same hull works for every label, including external labels. -/
theorem SpectralExpansionBound.system (h : SpectralExpansionBound a b B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hall : ∀ τ, Possible a τ → τ ∈ range b)
    (hg : ∀ x, Generates a (b x) (B x)) :
    SpectralSystem a b (fun x => spectralHull a b B (B x)) := by
  refine ⟨fun x => (hg x).replace ?_ (h.hull_small hr hp (hg x).small),?_,
    fun _ _ hxy => spectralHull_nested hxy⟩
  · rw [sdiff_eq_empty.mpr subset_spectralHull]
    exact (belowIdeal a _).empty_small
  intro x
  refine Subset.antisymm ?_ (subset_pcfClosure hr _)
  intro i hi
  obtain ⟨y,hy⟩ := hall _ (possible_coordinate a hr i)
  exact spectralHull_stable ⟨y,hy.symm ▸ (show OnSupport a (spectralHull a b B (B x)) (a i)
    from hi),(hg y).fiber hr hp hy.symm⟩

end InfinitaryCombinatorics.PCF
