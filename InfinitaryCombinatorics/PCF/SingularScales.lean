import InfinitaryCombinatorics.PCF.GammaNoHoles
import InfinitaryCombinatorics.PCF.PointwiseCover

/-!
# Scales on singular cardinals, without arithmetic hypotheses

A tail scale is a true cofinality for the dual of the order-tail filter.
For a progressive product this identifies a precise obstruction to
realizing its maximum on the tails. At μ⁺, diagonal directedness removes
that obstruction. Interpolation supplies a cofinal set of factors with
the right maximum, not a bound on the cardinality of the full product.

See Shelah, *Cardinal Arithmetic*, and Lambie-Hanson, *Good and bad points
in scales*, §1 (existence of scales).
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} [LinearOrder I] {a : I → Cardinal.{u}}
  {μ τ : Cardinal.{u}}

theorem tail_eventually_iff [Nonempty I] {P : I → Prop} :
    (SetIdeal.ofFilter Filter.atTop).Eventually P ↔ ∃ i, ∀ j ≥ i, P j := by
  change {i | P i} ∈ SetIdeal.dual (SetIdeal.ofFilter Filter.atTop) ↔ _
  rw [SetIdeal.dual_ofFilter, Filter.mem_atTop_sets]
  rfl

/-- Both strict increase and cofinality use the actual order tails.
No independent ideal extending the bounded ideal is sufficient here. -/
theorem tailScale_iff_tcf [Nonempty I] (hr : ∀ i, (a i).IsRegular) (ht : τ.IsRegular) :
    Nonempty (TailScale a (Point τ)) ↔
    HasTrueCofinality (frame a (SetIdeal.ofFilter Filter.atTop)) (length τ) := by
  have hj : (SetIdeal.ofFilter (Filter.atTop : Filter I)).IsProper := by
    rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  rw [tcf_iff_strict_sequence hr hj ht]
  simp only [tail_eventually_iff]
  exact ⟨fun ⟨F⟩ => ⟨F.seq,F.increasing,F.cofinal⟩,
    fun ⟨s,hs,hc⟩ => ⟨s,hs,hc⟩⟩

/-- When τ is the maximum of the spectrum, it is realized on the
tails exactly when every set small at threshold τ is bounded. -/
theorem tailScale_iff_threshold [Nonempty I] (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hm : IsGreatest {ν | Possible a ν} τ) :
    Nonempty (TailScale a (Point τ)) ↔
      (belowIdeal a τ).Le (SetIdeal.ofFilter Filter.atTop) := by
  have ht : τ.IsRegular := hm.1.1
  rw [tailScale_iff_tcf hr ht]
  refine ⟨fun h => below_le_of_directed (directed_of_tcf hr ht h le_rfl),fun h => ?_⟩
  obtain ⟨_,hs⟩ := pointwise_maximum hr hp
  rw [pointwise_cof hr hp hm.1 (fun _ h => hm.2 h)] at hs
  obtain ⟨s⟩ := strict_scale_of_tcf hr hs ht
  have hj : (SetIdeal.ofFilter (Filter.atTop : Filter I)).IsProper := by
    rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  exact tcf_of_scale a ht ((s.withLargerIdeal _ h).toScale hj)

/-- A cofinal family of regulars below μ whose spectrum does not
exceed μ⁺ already carries a scale on this very family. -/
theorem Factors.scale_of_spectrum (ha : Factors a μ) (hi : #I < μ)
    (hp : ∀ i, #I < a i) (hm : ∀ ν, Possible a ν → ν ≤ Order.succ μ) :
    Nonempty (TailScale a (Point (Order.succ μ))) := by
  obtain ⟨i,_⟩ := ha.tend _ hi
  letI : Nonempty I := ⟨i⟩
  obtain ⟨ν,hν,hlt⟩ := ha.possible_above hi
  have he := le_antisymm (hm ν hν) (Order.succ_le_of_lt hlt)
  apply (tailScale_iff_threshold ha.regular hp ⟨he ▸ hν,fun {_} => hm _⟩).mpr
  apply below_le_of_directed
  intro Y hY f
  obtain ⟨g,hg⟩ := ha.directed hi (Order.lt_succ_iff.mp hY) f
  refine ⟨g,fun y => ?_⟩
  obtain ⟨j,hj⟩ := hg y
  exact (tail_eventually_iff (I := I)).mpr ⟨j,fun r h => ⟨(hj r h).le,(hj r h).not_ge⟩⟩

/-- Thin an arbitrary unbounded set of labels to a strictly increasing
sequence indexed by the initial ordinal of cf μ. No assumption on the
order type of the original family is needed. -/
theorem singular_sequence (hm : μ.IsSingular) {b : X → Cardinal.{u}}
    (hr : ∀ x, (b x).IsRegular) (hl : ∀ x, b x < μ)
    (hu : ∀ ρ < μ, ∃ x, ρ < b x) :
    ∃ e : Point μ.ord.cof → X, StrictMono (b ∘ e) ∧ Factors (b ∘ e) μ ∧
      ∀ r, μ.ord.cof < b (e r) := by
  classical
  obtain ⟨R,c,hR,hc,_⟩ := singular_factors hm
  obtain ⟨f⟩ := Cardinal.eq.mp ((mk_ord_toType μ.ord.cof).trans hR.symm)
  let T := Point μ.ord.cof
  have step (r : T) (v : ∀ s, s < r → X) :
      ∃ x, (μ.ord.cof < b x ∧ c (f r) < b x) ∧ ∀ s h, b (v s h) < b x := by
    let L (s : Iio r) := b (v s.val s.property)
    have hL : (⨆ s, L s) < μ :=
      iSup_lt_of_lt_cof_ord (initial_small r) (fun _ => hl _)
    obtain ⟨x,hx⟩ := hu _ (max_lt (max_lt hm.cof_ord_lt (hc.below (f r))) hL)
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hx
    exact ⟨x,max_lt_iff.mp h₁,fun s h =>
      (le_ciSup (f := L) ⟨μ,forall_mem_range.mpr fun _ => (hl _).le⟩ ⟨s,h⟩).trans_lt h₂⟩
  let e : T → X := WellFounded.fix wellFounded_lt (fun r v => (step r v).choose)
  have rule (r) : (μ.ord.cof < b (e r) ∧ c (f r) < b (e r)) ∧ ∀ s < r, b (e s) < b (e r) := by
    have eq : e r = (step r (fun s _ => e s)).choose := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (step r (fun s _ => e s)).choose_spec
  have he : StrictMono (b ∘ e) := fun {_ r} h => (rule r).2 _ h
  refine ⟨e,he,⟨fun _ => hr _,fun _ => hl _,?_⟩,fun r => (rule r).1.1⟩
  intro ρ hρ
  obtain ⟨x,hx⟩ := hc.tend ρ hρ
  obtain ⟨r,rfl⟩ := f.surjective x
  exact ⟨r,fun s h => ((hx _ le_rfl).trans (rule r).1.2).trans_le (he.monotone h)⟩

/-- Shelah's scale theorem. The factors are regular, strictly increasing
and cofinal in μ, indexed by cf μ, above cf μ even at the first term.
The product has pointwise cofinality μ⁺ as well as a μ⁺-scale modulo
bounded sets. No cardinal-arithmetic bound is an input. -/
theorem singular_scale (hm : μ.IsSingular) :
    ∃ a : Point μ.ord.cof → Cardinal.{u}, StrictMono a ∧ Factors a μ ∧
      (∀ i, μ.ord.cof < a i) ∧ Order.cof (Section a) = Order.succ μ ∧
      Nonempty (TailScale a (Point (Order.succ μ))) := by
  obtain ⟨_,_,_,X,b,J,_,_,hr,hp,hl,hj,_,he,_,ht⟩ :=
    GammaRepresentable.succ hm le_rfl (Order.lt_succ _)
  have hu (ρ) (hρ : ρ < μ) : ∃ x, ρ < b x := by
    by_contra! h
    exact hj.not_eventually_of_forall_not (fun x => (h x).not_gt) (he ρ hρ)
  obtain ⟨e,hs,ha,hb⟩ := singular_sequence hm hr hl hu
  have hi := (mk_ord_toType μ.ord.cof).trans_lt hm.cof_ord_lt
  have hp' (r) : #(Point μ.ord.cof) < b (e r) := (mk_ord_toType _).trans_lt (hb r)
  have hmax (ν) (hv : Possible (b ∘ e) ν) : ν ≤ Order.succ μ :=
    ht.2 (possible_of_possible hr (fun i => (mk_le_of_injective
      (Function.Injective.of_comp hs.injective)).trans_lt (hp i))
      (fun r => possible_coordinate b hr (e r)) hv)
  obtain ⟨ν,hν,hlt⟩ := ha.possible_above hi
  have hν' := le_antisymm (hmax ν hν) (Order.succ_le_of_lt hlt)
  exact ⟨b ∘ e,hs,ha,hb,pointwise_cof ha.regular hp' (hν' ▸ hν) hmax,
    ha.scale_of_spectrum hi hp' hmax⟩

/-- Full square gives a very good scale on some strictly increasing
sequence of regulars, with no GCH assumption. -/
theorem singular_veryGood_of_square (hm : μ.IsSingular) (hs : JensenSquare μ) :
    ∃ a : Point μ.ord.cof → Cardinal.{u}, StrictMono a ∧ Factors a μ ∧
      ∃ F : TailScale a (Point (Order.succ μ)), VeryGoodScale F.seq := by
  obtain ⟨a,h,ha,_,_,⟨F⟩⟩ := singular_scale hm
  obtain ⟨G,_,hg⟩ := F.veryGood_of_square ha hm.aleph0_le hs
  exact ⟨a,h,ha,G,hg⟩

/-- The ordered transfer hypothesis gives stationary badness at the
specified cofinality on a scale chosen without cardinal arithmetic. -/
theorem singular_bad_of_transfer (hm : μ.IsSingular) (ht : τ.IsRegular)
    (hl : μ.ord.cof < τ) (hu : τ ≤ μ)
    (h : OrderedTransfer (Point (Order.succ μ)) (Point μ.ord.cof) μ τ) :
    ∃ a : Point μ.ord.cof → Cardinal.{u}, StrictMono a ∧ Factors a μ ∧
      ∃ F : TailScale a (Point (Order.succ μ)), BadScale F.seq ∧
        Stationary {δ | Order.cof (Iio δ) = τ ∧ BadAt F.seq δ} := by
  obtain ⟨a,hs,ha,_,_,⟨F⟩⟩ := singular_scale hm
  have hr := isRegular_succ hm.aleph0_le
  letI := Cardinal.noMaxOrder hr.aleph0_le
  letI := point_nonempty hr
  have hx : μ ≤ #(Point (Order.succ μ)) :=
    (Order.lt_succ _).le.trans_eq (mk_ord_toType _).symm
  have hc : τ < Order.cof (Point (Order.succ μ)) :=
    (hu.trans_lt (Order.lt_succ _)).trans_eq ((Ordinal.cof_toType _).trans hr.cof_ord).symm
  have hi := (mk_ord_toType μ.ord.cof).trans_lt hl
  exact ⟨a,hs,ha,F,F.bad_of_transfer (fun i => (ha.below i).le) hx ht hi hc h,
    F.stationary_bad_of_transfer (fun i => (ha.below i).le) hx ht hi hc h⟩

end InfinitaryCombinatorics.PCF
