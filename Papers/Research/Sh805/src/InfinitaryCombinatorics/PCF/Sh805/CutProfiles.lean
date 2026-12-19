import InfinitaryCombinatorics.PCF.Sh805.SplitLandings
import InfinitaryCombinatorics.PCF.Sh805.TrimmedLeaves

/-!
# Actual cofinality profiles at a common cut

Read both scales at the same cut, retaining the outer factors as well
as the flattened true cofinality over the specified ideal.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
open OrdinalProduct
universe u

section CutLengthFloor

variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}
  {L : Ideal X} {p : Point τ → Section b} {ρ : Cardinal.{u}}

/-- This also excludes a successor or zero inner cut when the
endpoint cofinalities are large. No ultrafilter is required. -/
theorem ScaleCut.cof_above (h : ScaleCut L p α g) (hs : RowScale L p)
    (hl : L.IsProper) (ha : L.Eventually fun x => ρ < (g x).cof) :
    ρ < Order.cof (Iio α) := by
  classical
  by_contra! hn
  obtain ⟨M,hM,hcard⟩ := Order.exists_cof_eq (Iio α)
  have step (i) : ∃ u : Ordinal.{u}, ρ < (g i).cof → u < g i ∧
      ∀ x ∈ M, ordinalRows p x.val i < g i → ordinalRows p x.val i < u := by
    by_cases hi : ρ < (g i).cof
    · let T := {x ∈ M | ordinalRows p x.val i < g i}
      have ht : #T < Order.cof (g i).ToType := by
        rw [Ordinal.cof_toType]
        exact ((mk_le_mk_of_subset (show T ⊆ M from fun _ h => h.1)).trans
          (hcard.le.trans hn)).trans_lt hi
      obtain ⟨b,hb⟩ := OrdinalProduct.bound_family ht
        (fun x : T => Ordinal.ToType.mk ⟨ordinalRows p x.val.val i,x.property.2⟩)
      refine ⟨(Ordinal.ToType.mk.symm b).val,fun _ =>
        ⟨(Ordinal.ToType.mk.symm b).property,?_⟩⟩
      intro x hx hlt
      have h' := Ordinal.ToType.mk.symm.strictMono (hb ⟨x,hx,hlt⟩)
      rw [OrderIso.symm_apply_apply] at h'
      exact h'
    exact ⟨0,fun h => (hi h).elim⟩
  choose d hd using step
  obtain ⟨y,hy⟩ := h.2 d (L.eventually_mono ha fun i hi => (hd i hi).1)
  obtain ⟨x,hx,hyx⟩ := hM y
  have hh : LtMod L d (ordinalRows p x.val) := by
    rcases hyx.eq_or_lt with rfl|hlt
    · exact hy
    exact hy.trans (hs.ord_inc hlt)
  exact hl.not_eventually_false (L.eventually_mono (L.eventually_and ha
    (L.eventually_and hh (h.1 x))) fun i hi =>
      hi.2.1.not_ge ((hd i hi.1).2 x hx hi.2.2).le)

/-- Only points with finite endpoint cofinality receive a default. -/
noncomputable def cutValue (g : X → Ordinal.{u}) (x : X) : Ordinal.{u} :=
  if ℵ₀ ≤ (g x).cof then g x else (ℵ₀ : Cardinal.{u}).ord

noncomputable def endpointCofs (g : X → Ordinal.{u}) (x : X) : Cardinal.{u} :=
  (cutValue g x).cof

theorem endpointCofs_actual {x : X} (hx : ℵ₀ ≤ (g x).cof) :
    endpointCofs g x = (g x).cof := by
  rw [endpointCofs,cutValue,if_pos hx]

theorem endpointCofs_regular (g : X → Ordinal.{u}) (x : X) :
    (endpointCofs g x).IsRegular := by
  refine ⟨?_,(Ordinal.cof_ord_cof _).ge⟩
  rw [endpointCofs,cutValue]
  split
  · assumption
  · exact isRegular_aleph0.cof_ord.ge

theorem sectionOrd_cof (z : Section a) (i : I) :
    (sectionOrd z i).cof = Order.cof (Iio (z i)) := by
  rw [Order.cof_Iio]
  let e := PrincipalSeg.relIsoTrans (Ordinal.ToType.mk (o := (a i).ord)).symm.toRelIsoLT
    (PrincipalSeg.ofElement (· < ·) (a i).ord)
  have he := congrArg (fun f : @PrincipalSeg (Point (a i)) Ordinal.{u} (· < ·) (· < ·) => f (z i))
    (Subsingleton.elim (Ordinal.typein (· < ·)) e)
  have hc := congrArg Ordinal.cof he.symm
  exact hc

/-- One law, one point and one ordinal endpoint are chosen first.
Even on an extension the tested cut is on the very same sequence. -/
def PersistentCut (L : Ideal X) {b : X → Cardinal.{u}} {τ : Cardinal.{u}}
    (p : Point τ → Section b) (α : Point τ) (g : X → Ordinal.{u})
    (ν : Cardinal.{u}) : Prop :=
  ∀ V : Ideal X, V.IsProper → L.Le V → ScaleCut V p α g ∧
    HasTrueCofinality (frame (endpointCofs g) V) (length ν)

theorem ScaleCut.persistent (h : ScaleCut L p α g) (hs : RowScale L p)
    (hv : ν.IsRegular) (hz : Order.cof (Iio α) = ν)
    (ha : L.Eventually fun x => ℵ₀ ≤ (g x).cof) :
    PersistentCut L p α g ν := by
  obtain ⟨q,hq,_,_⟩ := h.subsequence hs hv hz
  obtain ⟨y⟩ := point_nonempty hv
  let _ : Nonempty (Iio α) := ⟨q y⟩
  intro V hV hle
  have ht : ScaleCut V p α g := ExactUpper.mono h hle
  have hd : ScaleCut V p α (cutValue g) :=
    ExactUpper.congr ht (hle _ (L.eventually_mono ha fun x hx =>
      show g x = cutValue g x from (if_pos hx).symm))
  have h' : RowScale V p := by
    refine ⟨fun _ _ t => hle _ (hs.inc t),fun v => ?_⟩
    obtain ⟨u,hu⟩ := hs.cofinal v
    exact ⟨u,hle _ hu⟩
  obtain ⟨r,hr,_,hex⟩ := hd.subsequence h' hv hz
  have hi : OrdinalProduct.Increasing V (fun x => ordinalRows p (r x).val) :=
    fun _ _ t => h'.ord_inc (hr t)
  exact ⟨ht,hex.tcf hV hv hi (fun x => (endpointCofs_regular g x).aleph0_le)⟩

theorem SplitScales.cof_limit (w : SplitScales J D E π s)
    (hi : J.Eventually fun i => ScaleCut (D i) (s i) (z i) g)
    (hg : ∀ ρ < χ, (J.fubini D).Eventually fun x => ρ < (g x).cof) :
    ∀ ρ < χ, J.Eventually fun i => ρ < (sectionOrd z i).cof := by
  intro ρ hρ
  have ht : J.Eventually fun i => (D i).Eventually fun x => ρ < (g x).cof :=
    hg ρ hρ
  refine J.eventually_mono (J.eventually_and w.large (J.eventually_and hi ht)) ?_
  intro i h
  rw [sectionOrd_cof]
  exact h.2.1.cof_above (w.rows i h.1) (w.inner i h.1) h.2.2

/-- True readings on the outer, inner and flattened laws. In particular,
the extension in `ambient` need not be a sum of inner extensions. -/
structure SplitCutReadings (J : Ideal I) (D : I → Ideal X)
    {a : I → Cardinal.{u}} {b : X → Cardinal.{u}} {τ : Cardinal.{u}}
    (s : ∀ i, Point (a i) → Section b) (f : Point τ → Section a)
    (p : Point τ → Section b) (α : Point τ) (z : Section a)
    (g : X → Ordinal.{u}) (χ ν : Cardinal.{u}) : Prop where
  cut : Order.cof (Iio α) = ν
  flatLimit : ∀ ρ < χ, (J.fubini D).Eventually fun x => ρ < (g x).cof
  limit : ∀ ρ < χ, J.Eventually fun i => ρ < (sectionOrd z i).cof
  flatActual : (J.fubini D).Eventually fun x =>
    endpointCofs g x = (g x).cof ∧ (g x).cof < b x
  actual : J.Eventually fun i =>
    endpointCofs (sectionOrd z) i = (sectionOrd z i).cof ∧ (sectionOrd z i).cof < a i
  ambient : PersistentCut (J.fubini D) p α g ν
  outer : PersistentCut J f α (sectionOrd z) ν
  inner : J.Eventually fun i => PersistentCut (D i) (s i) (z i) g (endpointCofs (sectionOrd z) i)

theorem SplitScales.profiled (w : SplitScales J D E π s) (hs : RowScale J f)
    (hp : RowScale (J.fubini D) p) (hc : ℵ₀ < χ)
    (hv : ν.IsRegular) (hz : Order.cof (Iio α) = ν)
    (hf : ScaleCut (J.fubini D) p α g) (ho : ScaleCut J f α (sectionOrd z))
    (hi : J.Eventually fun i => ScaleCut (D i) (s i) (z i) g)
    (hg : ∀ ρ < χ, (J.fubini D).Eventually fun x => ρ < (g x).cof) :
    SplitCutReadings J D s f p α z g χ ν := by
  have hw := w.cof_limit hi hg
  have hu := (J.fubini D).eventually_mono (hg _ hc) fun _ h => h.le
  have ht := J.eventually_mono (hw _ hc) fun _ h => h.le
  obtain ⟨q,_,_,_⟩ := ho.subsequence hs hv hz
  obtain ⟨y⟩ := point_nonempty hv
  let _ : Nonempty (Iio α) := ⟨q y⟩
  refine ⟨hz,hg,hw,?_,?_,hf.persistent hp hv hz hu,ho.persistent hs hv hz ht,?_⟩
  · exact (J.fubini D).eventually_mono ((J.fubini D).eventually_and hu (hf.bound hp))
      fun _ h => ⟨endpointCofs_actual h.1,h.2⟩
  · exact J.eventually_mono (J.eventually_and ht (ho.bound hs))
      fun _ h => ⟨endpointCofs_actual h.1,h.2⟩
  have hu' : J.Eventually fun i => (D i).Eventually fun x => ℵ₀ ≤ (g x).cof := hu
  refine J.eventually_mono (J.eventually_and w.large
    (J.eventually_and hi (J.eventually_and ht hu'))) ?_
  intro i h
  exact h.2.1.persistent (w.rows i h.1) (endpointCofs_regular _ _)
    ((sectionOrd_cof z i).symm.trans (endpointCofs_actual h.2.2.1).symm) h.2.2.2

end CutLengthFloor

section SharedCutWitness

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

theorem SharedCutWitness.below (w : SharedCutWitness k G E T X Y i a R e x q L b c z) :
    ∀ l ∈ Y, l < i := by
  intro l hl
  obtain ⟨s,_,hs,_⟩ := w.trimmed.leaves l hl
  exact hs.trans (w.source.outer s).2

theorem SharedCutWitness.retained (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (hl : (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Le J) :
    J.Eventually (· ∈ Y) ∧ ∀ l < i, J.Eventually fun j => l < j := by
  let D := (Ideal.finiteSet ℕ).pushforward e
  have hs : D.Eventually (· ∈ range e) :=
    (Ideal.finiteSet ℕ).eventually_of_forall mem_range_self
  refine ⟨hl _ (D.eventually_mono hs w.trimmed.retain), fun l h => hl _ ?_⟩
  exact D.eventually_mono (D.eventually_and hs (w.source.cofinal _ h))
    fun j hj => (w.source.inner _ hj.1).finalSeg _ hj.2

theorem SharedCutWitness.low (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (ha : ∀ l, ℵ₀ ≤ k l) (hr : R ≤ r)
    (hy : J.Eventually (· ∈ Y)) (hf : ∀ l < i, J.Eventually fun j => l < j)
    {α : Point τ} {g' : Point δ → Ordinal.{u}}
    {F : Point τ → Section (fun l => finStep (k l) (m+1))}
    (p : RowScale J F) (hz : Order.cof (Iio α) = finStep (k i) (r+1))
    (hc : ScaleCut J F α g') :
    J.Eventually fun l => (g' l).cof < k l := by
  by_contra hn
  obtain ⟨U,hu,hle,hg⟩ :=
    (SetIdeal.positive_iff_ultra J {l | ¬ (g' l).cof < k l}).mp hn
  have hU : CutLaw Y i U :=
    ⟨hu,hle _ (J.eventually_mono hy fun l h => ⟨h,w.below l h⟩),
      fun l h => hle _ (hf l h)⟩
  have hv := finStep_regular (ha i) r
  obtain ⟨u,_,_⟩ := fundamental hz.symm
  obtain ⟨x₀⟩ := point_nonempty hv
  let _ : Nonempty (Iio α) := ⟨u x₀⟩
  have hc' : ScaleCut U F α g' := OrdinalProduct.ExactUpper.mono hc hle
  have p' : RowScale U F := by
    refine ⟨fun _ _ hx => hle _ (p.inc hx),fun y => ?_⟩
    obtain ⟨l,h⟩ := p.cofinal y
    exact ⟨l,hle _ h⟩
  obtain ⟨l,_,ht⟩ := hc'.slot p' hu ha (hle _ (J.eventually_mono hy w.singular)) hv hz
    (U.eventually_mono hg fun _ hj => le_of_not_gt hj)
  exact w.omitted U hU l r hr ht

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
  have _ : Infinite (Point δ) := infinite_iff.mpr hI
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

end SharedCutWitness

end InfinitaryCombinatorics.PCF
