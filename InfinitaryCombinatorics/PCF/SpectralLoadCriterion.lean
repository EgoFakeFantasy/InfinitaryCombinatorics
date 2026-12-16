import InfinitaryCombinatorics.PCF.SpectralPrefixBound

/-!
# Exact width criterion for a light book

Here the reverse implication characterizes the *auxiliary incidence
condition*, not the existence of strong nesting.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ : Cardinal.{u}}

/-- A light book bounds the entire spectrum of any prefix at the
cardinality of the prefix bound, not just the first occurrences. -/
theorem LightBook.prefix (book : LightBook a {ν | Possible a ν})
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hμ : ℵ₀ ≤ μ) (hs : #I ≤ μ) :
    ∃ f : Point μ → Cardinal.{u}, ∀ ν, OnSupport a {i | a i ≤ μ} ν → ν ∈ range f := by
  classical
  obtain ⟨X,b,G,cover,hg,sp⟩ := book
  let A (i) := {x | i ∈ G x ∧ a i ≤ μ}
  let T := ⋃ i, A i
  have ha (i) : #(A i) ≤ μ := by
    rcases (A i).eq_empty_or_nonempty with e|⟨_,_,h⟩
    · rw [e,mk_eq_zero_iff.mpr (by infer_instance)]
      exact zero_le
    exact ((mk_le_mk_of_subset (show A i ⊆ {x | i ∈ G x} from fun _ h => h.1)).trans
      (sp i).le).trans h
  have ht : #T ≤ μ := mk_iUnion_le_sum_mk.trans <|
    (sum_le_mk_mul_iSup _).trans <| (mul_le_mul' hs (ciSup_le' ha)).trans (mul_eq_self hμ).le
  obtain ⟨e⟩ : Nonempty (T ↪ Point μ) := ht.trans (mk_ord_toType _).ge
  let f (i : Point μ) := if h : ∃ x, e x = i then b h.choose.val else 0
  refine ⟨f,?_⟩
  rintro ν ⟨U,hu,pos,hc⟩
  obtain ⟨ν',hν,h⟩ := ultra_tcf_indexed hr hu
  obtain rfl := unique_tcf _ hc h
  obtain ⟨x,rfl⟩ := cover (show Possible a ν from ⟨hν,U,hu,hc⟩)
  have px : x ∈ T := by
    have ev := (hu.small_or_compl_small _).resolve_left (ultra_generator hr hp (hg x) hu hc)
    by_contra hx
    exact pos (U.subset_small ev fun i w hi => hx (mem_iUnion.mpr ⟨i,hi,w⟩))
  refine ⟨e ⟨x,px⟩,?_⟩
  have h₀ : ∃ t, e t = e ⟨x,px⟩ := ⟨_,rfl⟩
  have he₀ : f (e ⟨x,px⟩) = b h₀.choose.val := dif_pos h₀
  rw [he₀,e.injective h₀.choose_spec]

/-- At the actual factor limits, initial width at most μ and first
occurrence width at most μ are both equivalent to a light book. -/
theorem light_book_iff_prefix (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    LightBook a {ν | Possible a ν} ↔ ∀ μ, FactorLimit a μ →
      ∃ f : Point μ → Cardinal.{u}, ∀ ν, OnSupport a {i | a i ≤ μ} ν → ν ∈ range f := by
  refine ⟨fun h μ hm => h.prefix hr hp (hm.singular hr hp).aleph0_le (hm.size hp).2.le,?_⟩
  intro h
  apply light_book_of_first_lists hr hp
  intro μ hm
  obtain ⟨f,hf⟩ := h μ hm
  exact ⟨f,fun ν hν => hf ν (hν.2.1.mono fun _ hi => (show _ < μ from hi).le)⟩

end InfinitaryCombinatorics.PCF
