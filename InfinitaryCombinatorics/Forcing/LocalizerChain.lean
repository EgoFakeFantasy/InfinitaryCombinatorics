import InfinitaryCombinatorics.Forcing.RelativeLocalizer

/-! Two conditions with the same prefix amalgamate whenever their
first coordinates are compatible. This lifts ccc and σ-linkedness. -/
namespace InfinitaryCombinatorics.Forcing.RelativeLocalizer
open Set

variable {P : Type} [Preorder P] {h : ℕ → ℕ}

theorem amalgamate (grow : Localizer.Grows h) {p q : Stage P h} (eq : p.stem = q.stem)
    (cmp : Compatible p.base q.base) : Compatible p q := by
  classical
  obtain ⟨b,l,m⟩ := cmp
  let F := p.req ∪ q.req
  obtain ⟨k,hk⟩ := grow (2 * F.card)
  have fit (n : ℕ) (hn : p.stem.1 ≤ n) : F.card ≤ h n := by
    have a := p.room n hn
    have r := q.room n ((congrArg Sigma.fst eq).ge.trans hn)
    exact (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨t,_,_,u⟩ := fill b p.stem F fit (max k p.stem.1) (le_max_right _ _)
    (fun n hn => (hk n ((le_max_left _ _).trans hn)).le)
  exact ⟨t,u p l rfl Finset.subset_union_left,u q m eq.symm Finset.subset_union_right⟩

theorem ccc (grow : Localizer.Grows h) (cc : CCC P) : CCC (Stage P h) := by
  intro A anti
  have sub (s : Localizer.Prefix h) : {p ∈ A | p.stem = s}.Countable := by
    let T := {p ∈ A | p.stem = s}
    have same (p q : Stage P h) (hp : p ∈ T) (hq : q ∈ T)
        (c : Compatible p.base q.base) : p = q := by
      by_contra ne
      exact anti hp.1 hq.1 ne (amalgamate grow (hp.2.trans hq.2.symm) c)
    have cnt : (Stage.base '' T).Countable := by
      apply cc
      rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ ne cmp
      exact ne (congrArg Stage.base (same _ _ hp hq cmp))
    exact MapsTo.countable_of_injOn (f := Stage.base) (s := T)
      (fun _ x => mem_image_of_mem _ x) (fun p hp q hq e =>
        same p q hp hq ⟨p.base,le_rfl,e.le⟩) cnt
  refine (countable_iUnion sub).mono fun p hp => ?_
  exact mem_iUnion.mpr ⟨p.stem,hp,rfl⟩

theorem sigmaLinked (grow : Localizer.Grows h) (link : SigmaLinked P) :
    SigmaLinked (Stage P h) := by
  obtain ⟨A,ha,cov⟩ := link
  have : Nonempty (Localizer.Prefix h) := ⟨⟨0,fun i => Fin.elim0 i⟩⟩
  obtain ⟨s,onto⟩ := exists_surjective_nat (ℕ × Localizer.Prefix h)
  refine ⟨fun n => {p | p.base ∈ A (s n).1 ∧ p.stem = (s n).2},?_,?_⟩
  · intro n p hp q hq _
    apply amalgamate grow (hp.2.trans hq.2.symm)
    by_cases e : p.base = q.base
    · exact ⟨p.base,le_rfl,e.le⟩
    exact ha _ hp.1 hq.1 e
  intro p
  obtain ⟨i,hi⟩ := cov p.base
  obtain ⟨n,e⟩ := onto (i,p.stem)
  exact ⟨n,by simp [e,hi]⟩

end InfinitaryCombinatorics.Forcing.RelativeLocalizer
