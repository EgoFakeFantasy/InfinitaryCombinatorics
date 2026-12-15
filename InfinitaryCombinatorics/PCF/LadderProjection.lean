import InfinitaryCombinatorics.PCF.OrdinalTrichotomy
import InfinitaryCombinatorics.PCF.Stabilization
import InfinitaryCombinatorics.PCF.Profile

/-!
# Simultaneous ladder projection and cofinality profiles

The club-guessing argument of Abraham–Magidor, *Cardinal Arithmetic*,
§2 (Theorems 2.15 and 2.21, Lemma 2.19), is used through the existing
stabilization theorem. We stabilize *graphs of lower grid segments* in
one product ideal. This avoids both a power-set gap and a union of the
exceptional sets for different grid labels.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {J : Ideal I} {a : I → Cardinal.{u}}
  {κ μ θ τ : Cardinal.{u}}

namespace OrdinalProduct

/-- Domination on the ladder of cofinality κ⁺⁺⁺ suffices for bounding
all grids with at most κ entries per coordinate. The exceptional set in
the ladder hypothesis can depend on the endpoint, not on the rung. -/
theorem projects_of_ladder {f : Point θ → I → Ordinal.{u}}
    (hθ : θ.IsRegular) (hk : ℵ₀ ≤ κ) (hi : #I ≤ κ)
    (hlt : Order.succ (Order.succ (Order.succ κ)) < θ)
    (inc : Increasing J f)
    (hl : ∀ y, J.Eventually fun i =>
      ∀ x ∈ ladder (Order.succ (Order.succ (Order.succ κ))) y, f x i ≤ f y i) :
    Projects J f (Order.succ κ) := by
  classical
  intro S hs hS
  have embed (i) : Nonempty (S i ↪ Point κ) := by
    rw [← lift_mk_le',Cardinal.lift_id'.{u,u+1},Point,mk_ord_toType]
    have h := hs i
    rw [Cardinal.lift_succ] at h
    exact Order.lt_succ_iff.mp h
  let e (i) := Classical.choice (embed i)
  let A := I × Point κ
  let K := J.fubini fun i => (Ideal.emptyOnly (Point κ)).pushforward (Prod.mk i)
  let B (x : Point θ) : Set A :=
    {p | ∃ z : S p.1, e p.1 z = p.2 ∧ z.val < f x p.1}
  have size : #A + 1 < Order.succ κ := by
    have h : #A ≤ κ := by
      simp only [A,mk_prod,Cardinal.lift_id,Point,mk_ord_toType]
      exact (mul_le_mul' hi le_rfl).trans_eq (mul_eq_self hk)
    exact Order.lt_succ_iff.mpr ((add_le_add_left h 1).trans_eq (add_one_eq hk))
  have mono (x y) (h : x ≤ y) : K.Small (· ∈ (B x \ B y : Set A)) := by
    rcases h.eq_or_lt with rfl | h
    · rw [diff_self]
      exact K.empty_small
    apply J.eventually_mono (inc h)
    rintro i hxy z ⟨⟨w,hw,hw'⟩,hn⟩
    exact hn ⟨w,hw,hw'.trans hxy⟩
  have hχ := isRegular_succ hk
  have hσ := isRegular_succ hχ.aleph0_le
  have hτ := isRegular_succ hσ.aleph0_le
  obtain ⟨x,hx⟩ := stabilizes (J := K) hχ hσ hτ hθ size
    (Order.lt_succ _) (Order.lt_succ _) hlt B mono (by
      intro y
      apply J.eventually_mono (hl y)
      rintro i hxy z ⟨⟨t,ht,w,hw,hw'⟩,hn⟩
      exact hn ⟨w,hw,hw'.trans_le (hxy _ ht)⟩)
  letI := Cardinal.noMaxOrder hθ.aleph0_le
  refine ⟨x, fun y => ?_⟩
  obtain ⟨t,ht⟩ := exists_gt y
  refine J.eventually_mono (J.eventually_and (inc ht) (hx t)) fun i h => ?_
  have hd := project_spec (hS x i)
  let z : S i := ⟨_,hd.1⟩
  apply lt_of_not_ge
  intro hle
  apply h.2 (e i z)
  refine ⟨⟨z,rfl,hle.trans_lt h.1⟩,?_⟩
  rintro ⟨w,hw,hlt⟩
  exact hd.2.not_gt ((congrArg Subtype.val ((e i).injective hw)).symm.trans_lt hlt)

/-- Bounds along every relevant ladder yield a single exact upper
bound whose cofinality profile tends to μ, not a different bound for
each lower cutoff. -/
theorem exact_of_ladders [Infinite I] {f : Point θ → I → Ordinal.{u}}
    (hθ : θ.IsRegular) (hm : μ.IsSingular) (hi : #I < μ) (ht : μ < θ)
    (inc : Increasing J f)
    (hl : ∀ τ < μ, ∀ y, J.Eventually fun i => ∀ x ∈ ladder τ y, f x i ≤ f y i) :
    ∃ h, LeastUpper J f h ∧ ExactUpper J f h ∧
      ∀ ρ < μ, J.Eventually fun i => ρ < (h i).cof := by
  have hp (κ) (hi' : #I ≤ κ) (hk : κ < μ) : Projects J f (Order.succ κ) := by
    have h3 := hm.isSuccLimit.succ_lt (hm.isSuccLimit.succ_lt (hm.isSuccLimit.succ_lt hk))
    exact projects_of_ladder hθ ((aleph0_le_mk I).trans hi') hi'
      (h3.trans ht) inc (hl _ h3)
  have hco : Order.succ #I < Order.cof (Point θ) := by
    exact ((hm.isSuccLimit.succ_lt hi).trans ht).trans_eq
      ((Ordinal.cof_toType θ.ord).trans hθ.cof_ord).symm
  have h0 := hp _ le_rfl hi
  obtain ⟨h,hh⟩ := h0.least_upper inc (Order.lt_succ _) hco
  refine ⟨h,hh,hh.exact_of_projects ((aleph0_le_mk I).trans (Order.le_succ _)) h0,?_⟩
  intro ρ hρ
  have he := hh.cof_of_projects
    ((aleph0_le_mk I).trans ((le_max_left #I ρ).trans (Order.le_succ _)))
    (hp _ (le_max_left _ _) (max_lt hi hρ))
  exact J.eventually_mono he fun _ h => (le_max_right _ _).trans_lt ((Order.lt_succ _).trans_le h)

/-- An exact bound with infinite coordinate cofinalities recovers the
true cofinality in the product of the actual cofinality profile, over
the same ideal on exactly the same index type. -/
theorem ExactUpper.tcf {f : Point θ → I → Ordinal.{u}} {h : I → Ordinal.{u}}
    (he : ExactUpper J f h) (hj : J.IsProper) (hθ : θ.IsRegular)
    (inc : Increasing J f) (hc : ∀ i, ℵ₀ ≤ (h i).cof) :
    HasTrueCofinality (frame (fun i => (h i).cof) J) (length θ) := by
  classical
  let b (i) := (h i).cof
  choose e hem hec using fun i =>
    fundamental (κ := b i) (T := (h i).ToType) (Ordinal.cof_toType _).symm
  let q (i) (x : Point (b i)) := (Ordinal.ToType.mk.symm (e i x)).val
  have hq (i) : StrictMono (q i) :=
    fun _ _ hxy => Ordinal.ToType.mk.symm.strictMono (hem i hxy)
  have lt (i x) : q i x < h i := (Ordinal.ToType.mk.symm (e i x)).property
  have coord (x : Point θ) (i) : ∃ t : Point (b i), f x i < h i → f x i ≤ q i t := by
    by_cases hlt : f x i < h i
    · obtain ⟨_,⟨t,rfl⟩,ht⟩ := hec i (Ordinal.ToType.mk ⟨f x i,hlt⟩)
      have hle := Ordinal.ToType.mk.symm.monotone ht
      rw [OrderIso.symm_apply_apply] at hle
      exact ⟨t,fun _ => hle⟩
    exact ⟨Ordinal.ToType.mk ⟨0,ord_pos.mpr (aleph0_pos.trans_le (hc i))⟩,
      fun h => (hlt h).elim⟩
  choose d hd using coord
  have next (g : Section b) : ∃ x, LtMod J (fun i => q i (g i)) (f x) :=
    he.2 _ (J.eventually_of_forall fun i => lt i (g i))
  have dir : (frame b J).PointwiseStrictDirectedBelow θ := by
    intro X hx g
    choose r hr using fun x => next (g x)
    obtain ⟨z,hz⟩ := strict_bound hθ hx r
    refine ⟨d z, fun x => ?_⟩
    apply J.eventually_mono (J.eventually_and (hr x) (J.eventually_and (inc (hz x)) (he.1 z)))
    intro i hi
    have hlt := (hq i).lt_iff_lt.mp ((hi.1.trans hi.2.1).trans_le (hd z i hi.2.2))
    exact ⟨hlt.le,hlt.not_ge⟩
  obtain ⟨s⟩ := pointwiseStrictDominatingSequence_of_directedBelow hθ dir d
  apply tcf_of_scale b hθ
  refine PointwiseStrictScale.toScale (F := frame b J) ⟨s.seq,s.increasing,?_⟩ hj
  intro g
  obtain ⟨x,hx⟩ := next g
  refine ⟨x,?_⟩
  apply J.eventually_mono (J.eventually_and hx (J.eventually_and (he.1 x) (s.dominates x)))
  intro i hi
  exact ((hq i).lt_iff_lt.mp (hi.1.trans_le (hd x i hi.2.1))).le.trans hi.2.2.1

/-- Simultaneous ladder obedience. At each stage we bound only the
ladder matching the cofinality of that stage. All other ladders at the
stage are empty. A prescribed family can be dominated pointwise. -/
theorem simultaneous_ladders (hr : ∀ i, (a i).IsRegular)
    (hd : (frame a J).PointwiseStrictDirectedBelow θ) (g : Point θ → Section a) :
    ∃ d : Point θ → Section a, (∀ x i, g x i ≤ d x i) ∧
      (∀ ⦃x y⦄, x < y → J.Eventually fun i => d x i < d y i) ∧
      ∀ τ y, ∀ x ∈ ladder τ y, ∀ i, τ < a i → d x i < d y i := by
  classical
  let c (y : Point θ) := Order.cof (Iio y)
  have step (y : Point θ) (v : ∀ x, x < y → Section a) :
      ∃ b : Section a, (∀ i, g y i ≤ b i) ∧
        (∀ x hx, J.Eventually fun i => v x hx i < b i) ∧
        ∀ x : ladder (c y) y, ∀ i, c y < a i → v x.val (ladder_lt x.property) i < b i := by
    obtain ⟨q,hq⟩ := hd (Iio y) (initial_small y) (fun x => v x.val x.property)
    change Section a at q
    have coord (i) : ∃ b : Point (a i), ∀ x : ladder (c y) y,
        c y < a i → v x.val (ladder_lt x.property) i < b := by
      by_cases hi : c y < a i
      · obtain ⟨b,hb⟩ := strict_bound (hr i) ((ladder_small y).trans_lt hi)
          (fun x : ladder (c y) y => v x.val (ladder_lt x.property) i)
        exact ⟨b,fun x _ => hb x⟩
      · exact ⟨q i,fun _ h => (hi h).elim⟩
    choose b hb using coord
    refine ⟨fun i => max (g y i) (max (q i) (b i)),fun _ => le_max_left _ _,?_,
      fun x i hi => (hb i x hi).trans_le ((le_max_right _ _).trans (le_max_right _ _))⟩
    intro x hx
    apply J.eventually_mono (hq ⟨x,hx⟩)
    intro i hi
    have hlt : v x hx i < q i := lt_of_not_ge hi.2
    exact hlt.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  let d : Point θ → Section a := wellFounded_lt.fix fun y v => (step y v).choose
  have spec (y) : (∀ i, g y i ≤ d y i) ∧
      (∀ x < y, J.Eventually fun i => d x i < d y i) ∧
      ∀ x : ladder (c y) y, ∀ i, c y < a i → d x.val i < d y i := by
    have eq : d y = (step y (fun x _ => d x)).choose := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (step y (fun x _ => d x)).choose_spec
  refine ⟨d,fun x => (spec x).1,fun {_ y} hxy => (spec y).2.1 _ hxy,?_⟩
  intro τ y x hx
  by_cases h : c y = τ
  · subst τ
    exact (spec y).2.2 ⟨x,hx⟩
  · have he : ladder τ y = ∅ := if_neg h
    exact (notMem_empty _ (he ▸ hx)).elim

/-- The true cofinality interpolation step for products tending to a
singular cardinal. No distinctness of labels, completeness of J or
power-set gap is used. The resulting factors are everywhere regular
and no larger than the original factors. -/
theorem profile_of_directed (hm : μ.IsSingular) (hi : #I < μ)
    (hr : ∀ i, (a i).IsRegular) (hb : ∀ i, a i < μ)
    (hj : J.IsProper) (he : ∀ ρ < μ, J.Eventually fun i => ρ < a i)
    (hθ : θ.IsRegular) (ht : μ < θ) (hd : (frame a J).PointwiseStrictDirectedBelow θ) :
    ∃ b : I → Cardinal.{u}, (∀ i, (b i).IsRegular) ∧ (∀ i, b i ≤ a i) ∧
      (∀ ρ < μ, J.Eventually fun i => ρ < b i) ∧ HasTrueCofinality (frame b J) (length θ) := by
  classical
  haveI : Infinite I := by
    apply infinite_iff.mpr
    by_contra! hn
    have hl := iSup_lt_of_lt_cof_ord
      (hn.trans_le ((isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le)) hb
    have hu : BddAbove (range a) := ⟨μ,forall_mem_range.mpr fun i => (hb i).le⟩
    exact hj.not_eventually_of_forall_not
      (fun i => (le_ciSup hu i).not_gt) (he _ hl)
  let g (i) : Point (a i) := Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  obtain ⟨d,_,hs,hl⟩ := simultaneous_ladders hr hd (fun _ => g)
  let f (x : Point θ) (i) := (Ordinal.ToType.mk.symm (d x i)).val
  have inc : Increasing J f := fun _ _ h =>
    J.eventually_mono (hs h) fun _ h => Ordinal.ToType.mk.symm.strictMono h
  obtain ⟨h,hle,hx,hc⟩ := exact_of_ladders hθ hm hi ht inc
    (fun τ hτ y => J.eventually_mono (he _ hτ) fun i hi x hx =>
      (Ordinal.ToType.mk.symm.strictMono (hl τ y x hx i hi)).le)
  have hbound := hle.2 (fun i => (a i).ord) (fun x =>
    J.eventually_of_forall fun i => (Ordinal.ToType.mk.symm (d x i)).property)
  let P (i) := h i ≤ (a i).ord ∧ ℵ₀ ≤ (h i).cof
  have hp : J.Eventually P :=
    J.eventually_mono (J.eventually_and hbound (hc _ hi)) fun _ h =>
      ⟨h.1,(aleph0_le_mk I).trans h.2.le⟩
  let t (i) := if P i then h i else (a i).ord
  have eq : J.Eventually fun i => t i = h i := J.eventually_mono hp fun _ h => if_pos h
  have hsize (i) : ℵ₀ ≤ (t i).cof := by
    by_cases h : P i
    · simpa only [t,if_pos h] using h.2
    · simpa only [t,if_neg h,(hr i).cof_ord] using (hr i).aleph0_le
  have hex : ExactUpper J f t :=
    ⟨fun x => J.eventually_mono (J.eventually_and (hx.1 x) eq) fun _ h =>
      h.1.trans_eq h.2.symm,
     fun z hz => hx.2 z (J.eventually_mono (J.eventually_and hz eq) fun _ h =>
      h.1.trans_eq h.2)⟩
  refine ⟨fun i => (t i).cof,fun i => ⟨hsize i,(Ordinal.cof_ord_cof _).ge⟩,?_,?_,
    hex.tcf hj hθ inc hsize⟩
  · intro i
    have hle : t i ≤ (a i).ord := by
      unfold t
      split
      · exact ‹P i›.1
      · exact le_rfl
    exact (Ordinal.cof_le_card _).trans ((Ordinal.card_le_card hle).trans_eq (card_ord _))
  · intro ρ hρ
    exact J.eventually_mono (J.eventually_and (hc _ hρ) eq) fun _ h =>
      h.1.trans_eq (congrArg Ordinal.cof h.2.symm)

end OrdinalProduct
end InfinitaryCombinatorics.PCF
