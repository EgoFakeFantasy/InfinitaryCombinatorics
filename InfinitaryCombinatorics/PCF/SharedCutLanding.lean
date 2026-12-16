import InfinitaryCombinatorics.PCF.SharedCutEndpoints

/-!
# One actual common landing for the three scales, with a low profile on the unchanged sum
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

theorem SharedCutWitness.landing (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (hk : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hn : a ≤ n) (hr : R ≤ r)
    {s : ∀ j, Point (L (n+1) j) → Section (fun l => finStep (k l) (n+1))}
    {A : Point (c (n+1)) → Section (L (n+1))}
    {F : Point (c (n+1)) → Section (fun l => finStep (k l) (n+1))}
    (hs : ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j))
    (hA : RowScale K A) (hF : RowScale (K.fubini (innerCutLaw x)) F) :
    PcfProject.Stationary {α : Point (c (n+1)) |
      Order.cof (Iio α) = finStep (k i) (r+1) ∧
      ∃ (g : Point δ → Ordinal.{u}) (y : Section (L (n+1))),
      SplitCutReadings K (innerCutLaw x) s A F α y g (k i) (finStep (k i) (r+1)) ∧
      SplitBoundary K (innerCutLaw x) s y g ∧
      ScaleCut (K.fubini (innerCutLaw x)) (flattenScale q s A) α g ∧
      (K.fubini (innerCutLaw x)).Eventually fun l => (g l).cof < k l} := by
  have hI : ℵ₀ ≤ #(Point δ) := h.uncountable.le.trans (mk_ord_toType _).ge
  haveI : Infinite (Point δ) := infinite_iff.mpr hI
  let W := K.fubini (innerCutLaw x)
  have hw : SplitScales K (innerCutLaw x) (range e) q s := ⟨w.source.split hk he,hs⟩
  have hl : (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Le W :=
    fun _ h' => he _ h'
  have hp := (w.source.split hk he).proper_flat
  obtain ⟨hY,hf⟩ := w.retained hl
  have hm := h.continuous.singular h.strict hi h.uncountable (h.large i)
  have hlim (ρ) (hρ : ρ < k i) : W.Eventually fun l => ρ < finStep (k l) (n+1) := by
    obtain ⟨j,hj,hj'⟩ := h.continuous i hi _ hρ
    exact W.eventually_mono (hf j hj)
      fun l h' => (hj'.trans (h.strict h')).trans (lt_finStep_succ _ _)
  have p := w.source.products h.aleph
  have ht := horizontalRow_extension h.aleph p.proper hp hl (p.flat (n+1))
  have ht' := true_length_regular (fun l => finStep_regular (h.aleph l) n) hp ht
  obtain ⟨ν,_,hv,hlo⟩ := (w.high h.aleph hp hl).2.2 n hn
  have hv' := finStep_regular (h.aleph i) r
  have hb : finStep (k i) (r+1) < c (n+1) :=
    (finStep_lt_omegaStep (k i) (r+1)).trans
      ((lt_finStep_succ _ n).trans_le (hlo.trans_eq (unique_tcf _ hv ht)))
  have hc := hw.common_landing hA hF (fun l => finStep_regular (h.aleph l) n) ht'
    hm (h.size i) hlim hv' (lt_finStep_succ _ r) hb
  refine PcfProject.stationary_mono ?_ hc
  rintro α ⟨hα,g,y,hg,hc',ht'',hb',ho,hx⟩
  exact ⟨hα,g,y,hw.profiled hA hF (h.uncountable.trans (h.large i)) hv' hα hg ho hx ht'',
    hb',hc',w.low h.aleph hr hY hf hF hα hg⟩

end InfinitaryCombinatorics.PCF
