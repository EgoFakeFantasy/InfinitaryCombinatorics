import InfinitaryCombinatorics.PCF.Ultra

/-! Cofinality profiles of exact bounds, using initial segments in the
original coordinates, including at an adjoined top. -/
namespace InfinitaryCombinatorics.PCF
open PcfProject Cardinal Set
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {θ : Cardinal.{u}}
  {J : Ideal I} {d : Point θ → Section a} {f : ClosedSection a}

abbrev Cut (f : ClosedSection a) (i : I) := {x : Point (a i) // ↑x < f i}

noncomputable def profile (f : ClosedSection a) (i : I) := Order.cof (Cut f i)

theorem profile_le (f : ClosedSection a) (i : I) : profile f i ≤ a i :=
  (Order.cof_le_cardinalMk _).trans ((mk_subtype_le _).trans_eq (mk_ord_toType _))

theorem fundamental {T : Type u} [LinearOrder T] [WellFoundedLT T]
    {κ : Cardinal.{u}} (h : κ = Order.cof T) :
    ∃ q : Point κ → T, StrictMono q ∧ IsCofinal (range q) := by
  obtain ⟨S, hs, ht⟩ := Ordinal.exists_ord_cof_eq T
  obtain ⟨e⟩ := Ordinal.type_eq.mp
    ((Ordinal.type_toType κ.ord).trans ((congrArg Cardinal.ord h).trans ht.symm))
  refine ⟨fun i => (e i).val, fun _ _ hi => e.map_rel_iff.mpr hi, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hs x
  obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
  exact ⟨y, ⟨i, congrArg Subtype.val hi⟩, hxy⟩

/-- Pad a short cofinal subset to a fixed length only at nonempty cuts. -/
theorem pad_cofinal {T : Type u} [LinearOrder T] (x : T)
    {κ : Cardinal.{u}} (h : Order.cof T ≤ κ) :
    ∃ q : Point κ → T, IsCofinal (range q) := by
  classical
  obtain ⟨S, hs, ht⟩ := Order.exists_cof_eq T
  have he : #S ≤ #(Point κ) := (ht.trans_le h).trans_eq (mk_ord_toType _).symm
  obtain ⟨e⟩ := (show Nonempty (S ↪ Point κ) from he)
  let q : Point κ → T := fun i => if hi : i ∈ range e then (Classical.choose hi).val else x
  refine ⟨q, fun y => ?_⟩
  obtain ⟨z, hz, hy⟩ := hs y
  let j : S := ⟨z, hz⟩
  have hj : e j ∈ range e := mem_range_self _
  refine ⟨z, ⟨e j, ?_⟩, hy⟩
  exact (dif_pos hj).trans (congrArg Subtype.val (e.injective (Classical.choose_spec hj)))

theorem Exact.profile_large (hf : Exact J d f) (hu : J.IsUltrafilterDual)
    (hr : θ.IsRegular)
    (inc : ∀ {α β}, α < β → (frame a J).eventuallyPointwiseLt (d α) (d β))
    {κ : Cardinal.{u}} (hk : 0 < κ) (hp : κ ^ #I < θ) :
    J.Eventually fun i => κ < profile f i := by
  classical
  by_contra hn
  let α₀ : Point θ := Ordinal.ToType.mk ⟨0, hr.ord_pos⟩
  let G : I → Prop := fun i => ↑(d α₀ i) < f i ∧ ¬ κ < profile f i
  have hg : J.Eventually G := J.eventually_and (hf.1 α₀)
    ((hu.eventually_or_eventually_not _).resolve_left hn)
  choose q hq using fun i (hi : G i) =>
    pad_cofinal (T := Cut f i) ⟨d α₀ i, hi.1⟩ (le_of_not_gt hi.2)
  let E : (I → Point κ) → Section a := fun c i =>
    if hi : G i then (q i hi (c i)).val else d α₀ i
  have he (c) : Below J (E c) f := by
    refine J.eventually_mono hg fun i hi => ?_
    simpa only [E, dif_pos hi] using (q i hi (c i)).property
  choose stage hs using fun c => hf.2 _ (he c)
  have hsize : #(I → Point κ) < θ := by
    simpa only [mk_arrow, lift_id, Point, mk_ord_toType] using hp
  obtain ⟨β, hβ⟩ := strict_bound hr hsize stage
  have hround (i) : ∃ t : Point κ, ∀ hi : G i, ↑(d β i) < f i →
      d β i ≤ (q i hi t).val := by
    by_cases h : G i ∧ ↑(d β i) < f i
    · obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hq i h.1 ⟨d β i, h.2⟩
      exact ⟨t, fun _ _ => ht⟩
    · exact ⟨Ordinal.ToType.mk ⟨0, ord_pos.mpr hk⟩, fun hi hb => (h ⟨hi, hb⟩).elim⟩
  choose c hc using hround
  have hle : (frame a J).eventuallyLe (d β) (E c) := by
    refine J.eventually_mono (J.eventually_and hg (hf.1 β)) fun i hi => ?_
    simpa only [frame, E, dif_pos hi.1] using hc i hi.1 hi.2
  exact ((frame a J).eventuallyLt_of_eventually_pointwiseStrict hu.isProper
    (inc (hβ c))).2 ((frame a J).eventuallyLe_trans hle (hs c))

end InfinitaryCombinatorics.PCF
