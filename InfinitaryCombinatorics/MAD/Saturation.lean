import InfinitaryCombinatorics.MAD.Abundance
import InfinitaryCombinatorics.MAD.Partition

/-! Saturation in Shelah's mod-finite sense (Sh:935, Definition 0.3(4)).
This is invariant under changes of representatives, unlike literal complete
separability. The two formulations are nevertheless equivalent for existence. -/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal

private theorem distinct_choices {I X : Type} (D : I → Set X) (h : ∀ i, #I ≤ #(D i)) :
    ∃ f : I → X, Function.Injective f ∧ ∀ i, f i ∈ D i := by
  classical
  obtain ⟨_, _, ord⟩ := exists_ord_eq_type_lt I
  have pick (i : I) (v : ∀ j, j < i → X) :
      ∃ x ∈ D i, ∀ j hj, v j hj ≠ x := by
    let past := range (fun j : Iio i => v j.val j.property)
    have sm : #past < #(D i) := (mk_range_le.trans_lt (mk_Iio_lt i ord)).trans_le (h i)
    obtain ⟨x, hx, hn⟩ := Set.not_subset.mp
      (show ¬ D i ⊆ past from fun inc => sm.not_ge (mk_le_mk_of_subset inc))
    exact ⟨x, hx, fun j hj eq => hn ⟨⟨j, hj⟩, eq⟩⟩
  let f : I → X := wellFounded_lt.fix (fun i v => (pick i v).choose)
  have ok (i) : f i ∈ D i ∧ ∀ j, j < i → f j ≠ f i := by
    have eq : f i = (pick i (fun j _ => f j)).choose := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (pick i (fun j _ => f j)).choose_spec
  refine ⟨f, ?_, fun i => (ok i).1⟩
  intro i j eq
  rcases lt_trichotomy i j with less | same | more
  · exact ((ok j).2 _ less eq).elim
  · exact same
  · exact ((ok i).2 _ more eq.symm).elim

variable {A : Set (Set ℕ)} {s : Set ℕ}

/-- A continuum-sized antichain modulo finite inside a given positive set.
Column k receives distinct points from rows 0 through k. Thus infinitely many
columns meet every row infinitely often, while finite overlaps cost only
finitely many points, not a finite union of *infinite* rows. -/
theorem positive_antichain (ha : MAD A) (hs : ¬ InIdeal A s) :
    ∃ I : Type, #I = 𝔠 ∧ ∃ D : I → Set ℕ,
      (∀ i, D i ⊆ s ∧ ¬ InIdeal A (D i)) ∧ Pairwise fun i j => (D i ∩ D j).Finite := by
  classical
  have htr := (TBE.MADSlicing.positive_iff ha s).mpr hs
  let e := htr.natEmbedding (TBE.MADSlicing.support A s)
  let a (n : ℕ) := (e n).val
  have hinj : Function.Injective a := Subtype.val_injective.comp e.injective
  have hi (n) : (a n ∩ s).Infinite := (e n).property.2
  obtain ⟨φ, hφ, mem⟩ := distinct_choices (fun p : ℕ × ℕ => a p.1 ∩ s)
    (fun p => (mk_le_aleph0_iff.mpr inferInstance).trans
      (aleph0_le_mk_iff.mpr (hi p.1).to_subtype))
  let piece (t : Set ℕ) := φ '' {p : ℕ × ℕ | p.2 ∈ t ∧ p.1 ≤ p.2}
  obtain ⟨M, hm, card⟩ := spectrum_max.1
  refine ⟨M, card, fun t => piece t.val, ?_, ?_⟩
  · intro t
    refine ⟨?_, (TBE.MADSlicing.positive_iff ha _).mp ?_⟩
    · rintro _ ⟨p, _, rfl⟩
      exact (mem p).2
    apply (infinite_range_of_injective hinj).mono
    rintro _ ⟨n, rfl⟩
    refine ⟨(e n).property.1, ?_⟩
    have inj : Function.Injective (fun k : ℕ => φ (n, k)) :=
      fun _ _ eq => congrArg Prod.snd (hφ eq)
    apply (((hm.1.2.1 _ t.property).diff (finite_lt_nat n)).image inj.injOn).mono
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨(mem (n, k)).1, (n, k), ⟨hk.1, le_of_not_gt hk.2⟩, rfl⟩
  · intro t u ne
    have sm := hm.1.2.2 _ t.property _ u.property (fun eq => ne (Subtype.ext eq))
    apply (sm.biUnion (fun k _ => (finite_le_nat k).image (fun n => φ (n,k)))).subset
    rintro _ ⟨⟨p, hp, rfl⟩, q, hq, eq⟩
    have := hφ eq
    subst q
    exact mem_iUnion₂.mpr ⟨p.2, ⟨hp.1, hq.1⟩, p.1, hp.2, rfl⟩

/-- Shelah's saturation: positive sets contain a member *modulo finite*. -/
def ShelahSaturated (A : Set (Set ℕ)) : Prop :=
  MAD A ∧ ∀ s, ¬ InIdeal A s → ∃ a ∈ A, AlmostSubset a s

theorem CompletelySeparable.shelahSaturated (ha : CompletelySeparable A) :
    ShelahSaturated A := by
  refine ⟨ha.mad, fun s hs => ?_⟩
  obtain ⟨a, h, hsub⟩ := ha.2 s hs
  exact ⟨a, h, almostSubset_of_subset hsub⟩

theorem ShelahSaturated.many (ha : ShelahSaturated A) (hs : ¬ InIdeal A s) :
    #{a ∈ A | AlmostSubset a s} = 𝔠 := by
  classical
  obtain ⟨I, hc, D, hd, hdis⟩ := positive_antichain ha.1 hs
  choose b hb he using fun i => ha.2 _ (hd i).2
  let f (i : I) : {a ∈ A | AlmostSubset a s} :=
    ⟨b i, hb i, (he i).trans (almostSubset_of_subset (hd i).1)⟩
  have inj : Function.Injective f := by
    intro i j eq
    have bij : b i = b j := congrArg Subtype.val eq
    by_contra ne
    exact ((he i).inter (bij.symm ▸ he j : AlmostSubset (b i) (D j))).infinite
      (ha.1.1.2.1 _ (hb i)) (hdis ne)
  exact le_antisymm ((mk_le_mk_of_subset (sep_subset _ _)).trans
    (spectrum_bounds ⟨_, ha.1, rfl⟩).2) (hc.ge.trans (mk_le_of_injective inj))

theorem shelahSaturated_iff_many :
    ShelahSaturated A ↔ MAD A ∧ ∀ s, ¬ InIdeal A s → #{a ∈ A | AlmostSubset a s} = 𝔠 := by
  refine ⟨fun h => ⟨h.1, fun _ => h.many⟩, fun h => ⟨h.1, fun s hs => ?_⟩⟩
  have hi : {a ∈ A | AlmostSubset a s}.Infinite := Set.infinite_coe_iff.mp
    (aleph0_le_mk_iff.mp (aleph0_lt_continuum.le.trans_eq (h.2 s hs).symm))
  obtain ⟨a, mem, sub⟩ := hi.nonempty
  exact ⟨a, mem, sub⟩

theorem ShelahSaturated.card (ha : ShelahSaturated A) : #A = 𝔠 := by
  have h := ha.many (ideal_proper_of_infinite_ad ha.1.1)
  simpa [AlmostSubset] using h

private theorem generated_le {X : Type} {F G : Set (Set X)}
    (h : ∀ a ∈ F, ∃ b ∈ G, AlmostSubset a b) {x : Set X} (hx : InIdeal F x) :
    InIdeal G x := by
  obtain ⟨S, fin, sub, cov⟩ := hx
  have closed {t u : Set X} (ht : InIdeal G t) (hu : AlmostSubset u t) : InIdeal G u := by
    obtain ⟨D, hd, hg, he⟩ := ht
    exact ⟨D, hd, hg, hu.trans he⟩
  refine closed ?_ cov
  clear cov
  induction S, fin using Set.Finite.induction_on with
  | empty => simpa using inIdeal_of_finite G (finite_empty (α := X))
  | @insert a S _ _ ih =>
    obtain ⟨b, hb, hab⟩ := h a (sub (mem_insert _ _))
    rw [biUnion_insert]
    exact (closed (inIdeal_of_mem hb) hab).union
      (ih (fun _ h' => sub (mem_insert_of_mem _ h')))

/-- The change can be different for each generator and need not have
uniformly bounded finite error. No maximality hypothesis is needed. -/
theorem finite_change_ideal {X : Type} {F : Set (Set X)} (f : F → Set X)
    (hf : ∀ a, AlmostEqual (f a) a.val) (x : Set X) :
    InIdeal (range f) x ↔ InIdeal F x := by
  constructor
  · apply generated_le
    rintro _ ⟨a, rfl⟩
    exact ⟨a.val, a.property, (hf a).1⟩
  · apply generated_le
    intro a ha
    exact ⟨f ⟨a, ha⟩, mem_range_self _, (hf ⟨a, ha⟩).2⟩

theorem ShelahSaturated.finite_change (ha : ShelahSaturated A) (f : A → Set ℕ)
    (hf : ∀ a, AlmostEqual (f a) a.val) : ShelahSaturated (range f) := by
  refine ⟨(finite_change_mad ha.1 f hf).1, fun x hx => ?_⟩
  obtain ⟨a, h, hsub⟩ := ha.2 x (mt (finite_change_ideal f hf x).mpr hx)
  exact ⟨f ⟨a, h⟩, mem_range_self _, (hf ⟨a, h⟩).1.trans hsub⟩

/-- Rectify representatives simultaneously, keeping any prescribed
subcontinuum-sized portion unchanged, even when the continuum is singular. -/
theorem ShelahSaturated.rectify (ha : ShelahSaturated A) (R : Set (Set ℕ)) (hr : #R < 𝔠) :
    ∃ f : A → Set ℕ, (∀ a, AlmostEqual (f a) a.val) ∧
      (∀ a, a.val ∈ R → f a = a.val) ∧ (∀ x, InIdeal (range f) x ↔ InIdeal A x) ∧
      CompletelySeparable (range f) := by
  classical
  let I := {x : Set ℕ // ¬ InIdeal A x}
  let D (i : I) := {a ∈ A | AlmostSubset a i.val} \ R
  have big (i : I) : #I ≤ #(D i) := by
    have upper : #I ≤ 𝔠 := by
      simpa only [mk_set, mk_nat, two_power_aleph0] using!
        mk_set_le {x : Set ℕ | ¬ InIdeal A x}
    refine upper.trans (le_of_not_gt fun bad => ?_)
    have inc : {a ∈ A | AlmostSubset a i.val} ⊆ D i ∪ R := by
      intro a h
      by_cases mem : a ∈ R
      · exact Or.inr mem
      exact Or.inl ⟨h, mem⟩
    exact (add_lt_of_lt aleph0_lt_continuum.le bad hr).not_ge
      ((ha.many i.property).ge.trans ((mk_le_mk_of_subset inc).trans (mk_union_le _ _)))
  obtain ⟨u, inj, hu⟩ := distinct_choices D big
  let f (a : A) := if h : ∃ i, u i = a.val then a.val ∩ h.choose.val else a.val
  have hf (a : A) : AlmostEqual (f a) a.val := by
    dsimp [f]
    split
    · rename_i h
      have he : AlmostSubset a.val h.choose.val := by
        exact Eq.mp (congrArg (fun x => AlmostSubset x h.choose.val) h.choose_spec)
          (hu h.choose).1.2
      exact ⟨almostSubset_of_subset inter_subset_left, (AlmostSubset.refl _).inter he⟩
    · exact AlmostEqual.refl _
  refine ⟨f, hf, ?_, finite_change_ideal f hf, (finite_change_mad ha.1 f hf).1.1, ?_⟩
  · intro a mem
    exact dif_neg (show ¬ ∃ i, u i = a.val from fun ⟨i, eq⟩ => (hu i).2 (eq.symm ▸ mem))
  · intro x hx
    let i : I := ⟨x, mt (finite_change_ideal f hf x).mpr hx⟩
    let a : A := ⟨u i, (hu i).1.1⟩
    refine ⟨f a, mem_range_self _, ?_⟩
    have h : ∃ j, u j = a.val := ⟨i, rfl⟩
    have eq : h.choose = i := inj h.choose_spec
    dsimp [f]
    rw [dif_pos h, eq]
    exact inter_subset_right

theorem exists_shelahSaturated_iff :
    (∃ A, ShelahSaturated A) ↔ ∃ A, CompletelySeparable A := by
  constructor
  · rintro ⟨A, ha⟩
    obtain ⟨f, _, _, _, h⟩ := ha.rectify ∅ (by simpa using aleph0_pos.trans aleph0_lt_continuum)
    exact ⟨range f, h⟩
  · rintro ⟨A, h⟩
    exact ⟨A, h.shelahSaturated⟩

/-- Adding a single common point leaves saturation and the ideal alone,
but the complementary co-singleton defeats literal containment. -/
theorem ShelahSaturated.insert_common (ha : ShelahSaturated A) (n : ℕ) :
    ShelahSaturated (range fun a : A => insert n a.val) ∧
    ¬ CompletelySeparable (range fun a : A => insert n a.val) := by
  let f (a : A) := insert n a.val
  have hf (a : A) : AlmostEqual (f a) a.val := by
    refine ⟨(finite_singleton n).subset ?_, almostSubset_of_subset (subset_insert _ _)⟩
    exact fun _ h => h.1.resolve_right h.2
  refine ⟨ha.finite_change f hf, fun h => ?_⟩
  have pos : ¬ InIdeal (range f) {n}ᶜ := by
    intro bad
    apply ideal_proper_of_infinite_ad h.1
    simpa only [compl_union_self] using bad.union (inIdeal_of_finite (range f) (finite_singleton n))
  obtain ⟨_, ⟨a, rfl⟩, sub⟩ := h.2 _ pos
  exact sub (mem_insert n a.val) (mem_singleton n)

end InfinitaryCombinatorics.MADTheory
