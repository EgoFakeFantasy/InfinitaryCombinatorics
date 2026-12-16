import InfinitaryCombinatorics.PCF.CutBatchSelection

/-!
# A common omitted anchor for a stationary set of countable cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C D E S H T X : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d a m n : ℕ}
  {i p j : Point δ}

/-- The same p works at all i. In particular the law at i can be
tested against destinations other than i. -/
structure SharedCutAnchor (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (p i : Point δ) (a : ℕ) : Prop where
  limit : i ∈ StrictLimitPoints E
  countable : Order.cof (Iio i) = ℵ₀
  below : omegaStep (k i) < μ
  early : p < i
  omitted : (p,0) ∉ G (horizontalRow k 0 i)
  avoid : ∀ n ≥ a, (p,n+1) ∉ G (horizontalRow k 0 i)
  own : ∀ n ≥ a, (i,n+1) ∈ G (horizontalRow k 0 i)
  anchor : ∃ K, CutLaw E i K ∧ RowAnchor μ G p K

theorem TracePlateau.common_floor (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hi : Order.cof (Iio i) = ℵ₀)
    (ho : (p,0) ∉ G (horizontalRow k 0 i))
    (ha : ∃ K, CutLaw E i K ∧ RowAnchor μ G p K) (hp : p < i) :
    ∃ a ≥ d, SharedCutAnchor k μ G E p i a := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨t,hit⟩ := exists_gt i
  obtain ⟨l,hl,htl⟩ := stationary_isCofinal q.stationary t
  have hb := (omegaStep_le (h.strict (hit.trans_le htl)) (q.singular l hl)).trans_lt (h.below l)
  obtain ⟨r,hr⟩ := missing_pure_tail h.aleph h.vertical h.system ho
  obtain ⟨s,hs⟩ := omegaStep_tail (h.aleph i) (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (h.vertical i) (r := fun n => (i,n+1))
    (fun _ => rfl) (h.system.generates _)
  refine ⟨max d (max r s),le_max_left _ _,ha.choose_spec.1.strict_limit,
    hi,hb,hp,ho,?_,?_,ha⟩
  · exact fun n hn => hr n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  exact fun n hn => hs n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))

end InfinitaryCombinatorics.PCF
