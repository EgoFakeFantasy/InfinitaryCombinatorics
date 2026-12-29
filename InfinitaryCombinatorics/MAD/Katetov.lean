import InfinitaryCombinatorics.MAD.FiniteSquare
import InfinitaryCombinatorics.MAD.PositiveDiagonal
import InfinitaryCombinatorics.MAD.Partition

/-!
# AD ideals between Fin and Fin²

O. Guzmán, *Katětov order on MAD families*, Lemma 10.
Chodounský and Guzmán, *Indestructibility of ideals and MAD families*,
p. 11, immediately before Proposition 33.

The upper reduction is bijective. The converse fails even for arbitrary
Katětov maps and on every positive restriction. The lower reduction is
strict precisely for maximal families (with the infinite-family convention).
-/

namespace InfinitaryCombinatorics
open Set SetIdeal PcfProject.Ideal

namespace SetIdeal
variable {I : SetIdeal ℕ}

theorem Admissible.fin_copy (hi : Admissible I) : CopyBelow (finiteSet ℕ) I :=
  ⟨Equiv.refl _,fun _ hs => hi.finite_small hs⟩

theorem Tall.not_katetov_fin (ht : Tall I) (hi : Admissible I) :
    ¬ Katetov I (finiteSet ℕ) := by
  rintro ⟨f,hf⟩
  have hfi : (range f).Infinite := by
    intro he
    exact infinite_univ ((show (f ⁻¹' range f).Finite from
      hf _ (hi.finite_small he)).subset (fun _ _ => mem_range_self _))
  obtain ⟨b,hb,hbi,hbs⟩ := ht _ hfi
  have hpre : (f ⁻¹' b).Finite := hf _ hbs
  refine hbi ((hpre.image f).subset fun x hx => ?_)
  obtain ⟨y,rfl⟩ := hb hx
  exact ⟨y,hx,rfl⟩

theorem kb_fin_of_not_tall (hn : ¬ Tall I) : KatetovBlass I (finiteSet ℕ) := by
  rw [tall_iff_orthogonal] at hn
  push Not at hn
  obtain ⟨b,hb,hi⟩ := hn
  let f (i : ℕ) := (hi.natEmbedding b i).val
  have inj : Function.Injective f := Subtype.val_injective.comp (hi.natEmbedding b).injective
  exact ⟨f,fun _ hs => hs.preimage inj.injOn,fun a ha =>
    ((hb a ha).preimage inj.injOn).subset fun i he => ⟨(hi.natEmbedding b i).property,he⟩⟩

theorem tall_iff_not_katetov_fin (hi : Admissible I) : Tall I ↔ ¬ Katetov I (finiteSet ℕ) :=
  ⟨fun h => h.not_katetov_fin hi,fun h => by
    by_contra hn
    exact h (kb_fin_of_not_tall hn).katetov⟩

theorem tall_iff_not_kb_fin (hi : Admissible I) : Tall I ↔ ¬ KatetovBlass I (finiteSet ℕ) :=
  ⟨fun h t => h.not_katetov_fin hi t.katetov,fun h => by
    by_contra hn
    exact h (kb_fin_of_not_tall hn)⟩

theorem kb_localize (I : SetIdeal ℕ) (s : Set ℕ) : KatetovBlass I (I.localize (· ∈ s)) :=
  ⟨id,fun _ h => h,fun _ ha => I.subset_small ha (fun _ hx => hx.1)⟩

end SetIdeal

namespace MADTheory
variable {A B : Set (Set ℕ)} {s : Set ℕ}

theorem generated_admissible (ha : R0.AlmostDisjoint A) : Admissible (generatedIdeal A) :=
  ⟨ideal_proper_of_infinite_ad ha,fun _ => inIdeal_of_finite _ (finite_singleton _)⟩

theorem mad_iff_not_katetov_fin (ha : R0.AlmostDisjoint A) :
    MAD A ↔ ¬ Katetov (generatedIdeal A) (finiteSet ℕ) :=
  (mad_iff_tall ha).trans (tall_iff_not_katetov_fin (generated_admissible ha))

theorem mad_iff_not_kb_fin (ha : R0.AlmostDisjoint A) :
    MAD A ↔ ¬ KatetovBlass (generatedIdeal A) (finiteSet ℕ) :=
  (mad_iff_tall ha).trans (tall_iff_not_kb_fin (generated_admissible ha))

/-- Even on an arbitrary positive restriction, Fin² cannot reduce to an
AD ideal. We use the existing positive pseudointersection theorem. -/
theorem generated_weakP_local (ha : ADFamily A) (hs : ¬ InIdeal A s) :
    WeakPIdeal ((generatedIdeal A).localize (· ∈ s)) := by
  intro r hr
  let Q (n : ℕ) := s \ r ⁻¹' Iic n
  have hq : Antitone Q := fun _ _ h => sdiff_subset_sdiff_right
    (preimage_mono (Iic_subset_Iic.mpr h))
  have hp (n : ℕ) : ¬ InIdeal A (Q n) := by
    have hi : InIdeal A ((r ⁻¹' Iic n) ∩ s) := small_finite_fibers hr (finite_Iic n)
    intro he
    exact hs ((he.union hi).mono fun x hx => by
      by_cases h : r x ≤ n
      · exact Or.inr ⟨h,hx⟩
      · exact Or.inl ⟨hx,h⟩)
  obtain ⟨b,hb,he⟩ := positive_diagonal ha hq hp
  refine ⟨b,fun h => hb (?_),fun n => (he n).subset (fun _ hx =>
    ⟨hx.1,fun h => h.2 (show _ ≤ n from hx.2.le)⟩)⟩
  have hi : InIdeal A (b ∩ s) := h
  exact (hi.union (inIdeal_of_finite _ (he 0))).mono fun x hx => by
    by_cases hx' : x ∈ s
    · exact Or.inl ⟨hx,hx'⟩
    · exact Or.inr ⟨hx,fun h' => hx' h'.1⟩

theorem generated_weakP (ha : R0.AlmostDisjoint A) : WeakPIdeal (generatedIdeal A) := by
  have h := generated_weakP_local ha.2 (ideal_proper_of_infinite_ad ha)
  intro r hr
  obtain ⟨b,hb,he⟩ := h r (fun n => (generatedIdeal A).subset_small (hr n)
    (fun _ hx => hx.1))
  exact ⟨b,fun hp => hb ((generatedIdeal A).subset_small hp (fun _ hx => hx.1)),he⟩

theorem finiteSquare_not_katetov_generated (ha : R0.AlmostDisjoint A) :
    ¬ Katetov finiteSquare (generatedIdeal A) :=
  (generated_weakP ha).not_finiteSquare

/-- Match a countable subfamily with the rows modulo finite via a
bijection. Each ideal element has only finitely many infinite traces. -/
theorem generated_copy_finiteSquare (ha : R0.AlmostDisjoint A) :
    CopyBelow (generatedIdeal A) finiteSquare := by
  let f := ha.1.natEmbedding A
  let a (n : ℕ) := (f n).val
  let R (n : ℕ) := {p : ℕ × ℕ | p.1 = n}
  have hr (n : ℕ) : (R n).Infinite :=
    (infinite_range_of_injective (f := (Prod.mk n : ℕ → ℕ × ℕ))
      (fun _ _ h => congrArg Prod.snd h)).mono (by rintro _ ⟨j,rfl⟩; exact rfl)
  have hd (n m : ℕ) (hn : n ≠ m) : (R n ∩ R m).Finite :=
    finite_empty.subset fun _ h => hn (h.1.symm.trans h.2)
  have inj : Function.Injective a := Subtype.val_injective.comp f.injective
  obtain ⟨e,he⟩ := exists_equiv_almostMatching R a hr (fun n => ha.2.1 _ (f n).property)
    hd (fun n m hn => ha.2.2 _ (f n).property _ (f m).property (inj.ne hn))
  refine ⟨e,fun b hb => (finiteSquare_small _).mpr ?_⟩
  apply ((ideal_traces_finite ha.2 hb).preimage inj.injOn).subset
  intro n hn
  refine ⟨(f n).property,fun hfin => hn ?_⟩
  have hpre : (e ⁻¹' (b ∩ a n)).Finite := hfin.preimage e.injective.injOn
  apply ((hpre.union (he n).2).image Prod.snd).subset
  intro j hj
  refine ⟨(n,j),?_,rfl⟩
  by_cases hm : e (n,j) ∈ a n
  · exact Or.inl ⟨hj,hm⟩
  · exact Or.inr ⟨rfl,hm⟩

/-- The endpoint strictness does not assume CH or definability. -/
theorem mad_sandwich (ha : MAD A) :
    CopyBelow (finiteSet ℕ) (generatedIdeal A) ∧
    ¬ Katetov (generatedIdeal A) (finiteSet ℕ) ∧
    CopyBelow (generatedIdeal A) finiteSquare ∧
    ¬ Katetov finiteSquare (generatedIdeal A) :=
  ⟨(generated_admissible ha.1).fin_copy,(mad_iff_not_katetov_fin ha.1).mp ha,
    generated_copy_finiteSquare ha.1,finiteSquare_not_katetov_generated ha.1⟩

/-- The two tests for a generated ideal work on any carrier. In
particular the generators need not be subsets of the naturals. -/
theorem katetovMap_generated_of_finite {X Y : Type} {B : Set (Set X)}
    {I : SetIdeal Y} {f : Y → X}
    (hr : ∀ u : Set X, u.Finite → I.Small (· ∈ (f ⁻¹' u : Set Y)))
    (ha : ∀ a ∈ B, I.Small (· ∈ (f ⁻¹' a : Set Y))) : KatetovMap (generatedIdeal B) I f := by
  rintro b ⟨F,hF,hsub,hcov⟩
  let U := ⋃ a ∈ F, a
  have hu : I.Small (· ∈ (f ⁻¹' U : Set Y)) := by
    unfold U
    clear hcov
    induction F, hF using Set.Finite.induction_on with
    | empty => simpa using (show I.Small (· ∈ (∅ : Set Y)) from I.empty_small)
    | @insert a F _ _ ih =>
      rw [biUnion_insert,preimage_union]
      exact I.union_small (ha a (hsub (mem_insert _ _))) (ih ((subset_insert _ _).trans hsub))
  have hd : I.Small (· ∈ (f ⁻¹' (b \ U) : Set Y)) := hr _ hcov
  exact I.subset_small (I.union_small hu hd) fun y hy =>
    or_iff_not_imp_left.mpr fun hn => ⟨hy,hn⟩

/-- An uncluttered criterion for arbitrary reductions from a generated
ideal: include the singleton tests when the family need not cover ω. -/
theorem katetovMap_generated_iff {Y : Type} {I : SetIdeal Y} {f : Y → ℕ} :
    KatetovMap (generatedIdeal A) I f ↔
      (∀ n, I.Small (· ∈ {y | f y = n})) ∧ ∀ a ∈ A, I.Small (· ∈ (f ⁻¹' a : Set Y)) := by
  refine ⟨fun h => ⟨fun n => h {n} (inIdeal_of_finite _ (finite_singleton n)),
    fun a ha => h a (inIdeal_of_mem ha)⟩,?_⟩
  exact fun ⟨hr,ha⟩ => katetovMap_generated_of_finite (fun _ => small_finite_fibers hr) ha

theorem generated_below_of_small {I : SetIdeal ℕ} (hi : Admissible I)
    (hs : SmallFamily I A) : KatetovMap (generatedIdeal A) I id :=
  katetovMap_generated_iff.mpr ⟨hi.2,hs⟩

/-- Coinitiality among *tall* admissible ideals, with any prescribed
small-set AD seed. The identity, not just some map, witnesses the reduction. -/
theorem small_mad_extension {I : SetIdeal ℕ} (hi : Admissible I) (ht : Tall I)
    (ha : ADFamily A) (hs : SmallFamily I A) :
    ∃ B, A ⊆ B ∧ MAD B ∧ KatetovMap (generatedIdeal B) I id := by
  classical
  let D := {B : Set (Set ℕ) | ADFamily B ∧ SmallFamily I B}
  have hub : ∀ c ⊆ D, IsChain (· ⊆ ·) c → c.Nonempty → ∃ B ∈ D, ∀ E ∈ c, E ⊆ B := by
    intro c hc hh _
    refine ⟨⋃₀ c,⟨⟨?_,?_⟩,?_⟩,fun E h => subset_sUnion_of_mem h⟩
    · rintro a ⟨B,hB,h⟩
      exact (hc hB).1.1 a h
    · rintro a ⟨B,hB,h⟩ b ⟨C,hC,k⟩ he
      by_cases eq : B = C
      · subst C
        exact (hc hB).1.2 a h b k he
      rcases hh hB hC eq with sub|sub
      · exact (hc hC).1.2 a (sub h) b k he
      · exact (hc hB).1.2 a h b (sub k) he
    · rintro a ⟨B,hB,h⟩
      exact (hc hB).2 a h
  obtain ⟨B,hsub,hmax⟩ := zorn_subset_nonempty D hub A ⟨ha,hs⟩
  have he := generated_below_of_small hi hmax.1.2
  have hmeet (s : Set ℕ) (hin : s.Infinite) : ∃ b ∈ B, (s ∩ b).Infinite := by
    by_contra hn
    obtain ⟨t,hsub',ht',hts⟩ := ht s hin
    have ho : t ∈ Orthogonal B := fun b hb =>
      (not_infinite.mp (fun h => hn ⟨b,hb,h⟩)).subset (inter_subset_inter_left _ hsub')
    have hm : insert t B ∈ D := by
      refine ⟨ad_insert_orthogonal hmax.1.1 ht' ho,?_⟩
      rintro b (rfl|hb)
      · exact hts
      · exact hmax.1.2 _ hb
    have htb : t ∈ B := hmax.2 hm (subset_insert _ _) (mem_insert _ _)
    exact ht' (by simpa using ho t htb)
  refine ⟨B,hsub,⟨⟨?_,hmax.1.1⟩,hmeet⟩,he⟩
  intro hb
  have hu : InIdeal B (⋃₀ B) := ⟨B,hb,Subset.rfl,by rw [sUnion_eq_biUnion]; exact .refl _⟩
  have hc : (⋃₀ B)ᶜ.Infinite := by
    intro hf
    exact hi.1 (I.subset_small (I.union_small (he (⋃₀ B) hu) (hi.finite_small hf))
      (fun x _ => em (x ∈ ⋃₀ B)))
  obtain ⟨b,hb',hi'⟩ := hmeet _ hc
  exact hi' (finite_empty.subset (fun _ hm => hm.1 ⟨b,hb',hm.2⟩))

theorem mad_coinitial {I : SetIdeal ℕ} (hi : Admissible I) (ht : Tall I) :
    ∃ B : Set (Set ℕ), MAD B ∧ CopyBelow (generatedIdeal B) I := by
  obtain ⟨B,_,hm,he⟩ := small_mad_extension (A := ∅) hi ht
    ⟨by simp,by simp⟩ (by simp [SmallFamily])
  exact ⟨B,hm,Equiv.refl _,he⟩

theorem ss_of_katetov (h : SS A) (hr : Katetov (generatedIdeal A) (generatedIdeal B)) :
    SS B :=
  ss_iff_generated.mpr ((ss_iff_generated.mp h).of_katetov hr)

end MADTheory

end InfinitaryCombinatorics
