import InfinitaryCombinatorics.PCF.Spectrum

/-! Directedness for progressive products. The interval argument follows
Shelah, Sh:580, §8. We keep the original index type even for repeated
labels. The first possible threshold is handled by a diagonal scale. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {θ : Cardinal.{u}} {J : Ideal I}

theorem interval_bound (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hθ : θ.IsRegular) (hsize : Order.succ #I < θ) (d : Point θ → Section a) :
    ∃ g : Section a, ∀ h : Section a, ∀ α : Point θ, ∃ β ≥ α,
      ∀ i, g i ≤ d β i → h i ≤ d β i := by
  classical
  by_contra! hn
  choose h t hit using hn
  -- Disjoint intervals at each coordinate, all hit by the same row.
  let X := Point (Order.succ #I)
  have step (x : X) (prev : ∀ y, y < x → Section a) :
      ∃ z : Section a, ∀ y : Iio x, ∀ i, h (prev y.val y.property) i < z i := by
    have ht : Ordinal.type (fun x y : X => x < y) ≤ (Order.succ #I).ord :=
      (Ordinal.type_toType _).le
    have hs : #(Iio x) < Order.succ #I :=
      lt_ord.mp ((Ordinal.typein_lt_type LT.lt x).trans_le ht)
    exact section_bound hr (fun i => (Order.lt_succ_iff.mp hs).trans_lt (hp i))
      (fun y : Iio x => h (prev y.val y.property))
  let g : X → Section a := wellFounded_lt.fix fun x prev => (step x prev).choose
  have sep (x y : X) (hxy : x < y) (i : I) : h (g x) i < g y i := by
    have he : g y = (step y (fun z _ => g z)).choose := WellFounded.fix_eq _ _ _
    rw [he]
    exact (step y (fun z _ => g z)).choose_spec ⟨x, hxy⟩ i
  obtain ⟨β, hb⟩ := strict_bound hθ ((mk_ord_toType _).trans_lt hsize)
    (fun x : X => t (g x))
  choose p hlo hhi using fun x => hit (g x) β (hb x).le
  have ne (x y : X) (hx : x < y) : p x ≠ p y := by
    intro he
    have h' := hhi x
    rw [he] at h'
    exact (hlo y).not_gt (h'.trans (sep x y hx (p y)))
  have hin : Function.Injective p := fun x y he =>
    le_antisymm (le_of_not_gt fun h' => ne y x h' he.symm)
      (le_of_not_gt fun h' => ne x y h' he)
  exact (Order.lt_succ #I).not_ge ((mk_ord_toType _).symm.trans_le (mk_le_of_injective hin))

/-- The upper bound modulo the next ideal comes with local scales
on every exceptional set. -/
theorem scale_supports (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hθ : θ.IsRegular) (hsize : Order.succ #I < θ) (d : Point θ → Section a)
    (hd : ∀ ⦃x y⦄, x < y → (frame a J).eventuallyPointwiseLt (d x) (d y)) :
    ∃ g : Section a, ∀ α, Nonempty (PointwiseStrictScale
      (frame a (J.localize fun i => g i ≤ d α i)) (length θ)) := by
  obtain ⟨g, hg⟩ := interval_bound hr hp hθ hsize d
  refine ⟨g, fun α => ⟨⟨d, fun {_ _} h => J.le_localize _ _ (hd h), ?_⟩⟩⟩
  intro h
  obtain ⟨β, hab, hb⟩ := hg h α
  have hle : (frame a J).eventuallyLe (d α) (d β) := by
    rcases hab.eq_or_lt with e | hlt
    · exact e ▸ (frame a J).eventuallyLe_refl _
    · exact J.eventually_mono (hd hlt) fun _ hi => hi.1
  exact ⟨β, J.subset_small hle fun i hi h' => hi.1 (hb i (hi.2.trans h'))⟩

theorem diagonal_support (hr : ∀ i, (a i).IsRegular)
    (hθ : θ.IsRegular) (hs : #I < θ) (J : Ideal I) :
    Nonempty (PointwiseStrictScale
      (frame a (J.localize fun i => a i = θ)) (length θ)) := by
  classical
  let e (i : I) (h : a i = θ) : Point θ ≃o Point (a i) := by
    subst θ
    exact OrderIso.refl _
  let d : Point θ → Section a := fun α i =>
    if h : a i = θ then e i h α else Ordinal.ToType.mk ⟨0, (hr i).ord_pos⟩
  refine ⟨⟨d, ?_, ?_⟩⟩
  · intro x y hxy
    apply J.subset_small J.empty_small
    intro i hi
    have h := (e i hi.2).strictMono (a := x) (b := y) hxy
    apply hi.1
    simp only [d, dif_pos hi.2]
    exact ⟨h.le, h.not_ge⟩
  · intro f
    obtain ⟨β, hb⟩ := strict_bound hθ hs (fun i =>
      if h : a i = θ then (e i h).symm (f i) else Ordinal.ToType.mk ⟨0, hθ.ord_pos⟩)
    refine ⟨β, J.subset_small J.empty_small fun i hi => hi.1 ?_⟩
    have h := hb i
    simp only [dif_pos hi.2] at h
    simp only [d, dif_pos hi.2]
    exact ((e i hi.2).symm_apply_le).mp h.le


variable (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
include hr hp

theorem bound_off_fiber {T : Type u} (he : Order.succ #I = θ) (hcard : #T = θ)
    (hsmall : J.Small (fun j => a j = θ)) (d : T → Section a) :
    ∃ g, ∀ t, (frame a J).eventuallyPointwiseLt (d t) g := by
  have step (j : I) : ∃ z : Point (a j), a j ≠ θ → ∀ t, (d t j : Point (a j)) < z := by
    rcases (he.symm.le.trans (Order.succ_le_of_lt (hp j))).eq_or_lt with hj | hj
    · exact ⟨Ordinal.ToType.mk ⟨0, (hr j).ord_pos⟩, fun hn => (hn hj.symm).elim⟩
    · obtain ⟨z, hz⟩ := strict_bound (hr j) ((hcard).trans_lt hj) (fun t => d t j)
      exact ⟨z, fun _ => hz⟩
  choose g hb using step
  exact ⟨g, fun t => J.subset_small hsmall fun j hj =>
    Classical.byContradiction fun hn => hj ⟨(hb j hn t).le, (hb j hn t).not_ge⟩⟩

theorem progressive_directed (κ : Cardinal.{u}) :
    (frame a (belowIdeal a κ)).PointwiseStrictDirectedBelow κ := by
  refine Cardinal.lt_wf.induction (motive := fun μ =>
    (frame a (belowIdeal a μ)).PointwiseStrictDirectedBelow μ) κ ?_
  intro μ ih T ht d
  change T → Section a at d
  by_cases h : ∀ i, #T < a i
  · obtain ⟨g, hg⟩ := section_bound hr h d
    exact ⟨g, fun j => (belowIdeal a μ).eventually_of_forall fun i =>
      ⟨(hg j i).le, (hg j i).not_ge⟩⟩
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hg := (hp i).trans_le hi
  have hle := below_mono a (Order.succ_le_of_lt ht)
  have hd := ih #T ht
  rcases isRegular_or_isSingular ((hr i).aleph0_le.trans hi) with hreg | hsing
  · rcases (Order.succ_le_of_lt hg).eq_or_lt with he | hs
    · obtain ⟨s⟩ := diagonal_support hr hreg hg (belowIdeal a #T)
      have hsmall := hle _ (small_of_local_scale hreg (X := {j | a j = #T}) s)
      exact bound_off_fiber hr hp he rfl hsmall d
    · obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType #T)
      obtain ⟨s⟩ := pointwiseStrictDominatingSequence_of_directedBelow hreg hd (fun α => d (e α))
      obtain ⟨g, hb⟩ := scale_supports hr hp hreg hs s.seq
        (J := belowIdeal a #T) (fun {_ _} hxy => s.increasing hxy)
      refine ⟨g, fun t => ?_⟩
      obtain ⟨α, rfl⟩ := e.surjective t
      obtain ⟨w⟩ := hb α
      have hw := hle _ (small_of_local_scale hreg (X := {j | g j ≤ (s.seq α j : Point (a j))}) w)
      apply (frame a (belowIdeal a μ)).eventuallyPointwiseLt_trans
        (y := s.seq α) (below_mono a ht.le _ (s.dominates α))
      exact (belowIdeal a μ).subset_small hw fun j hj => by
        change g j ≤ _
        exact le_of_not_gt fun hlt => hj ⟨hlt.le, hlt.not_ge⟩
  · exact (pointwiseStrictDirectedBelow_succ_of_isSingular hsing hd).withLargerIdeal
      _ (below_mono a ht.le) T (Order.lt_succ _) d

end InfinitaryCombinatorics.PCF
