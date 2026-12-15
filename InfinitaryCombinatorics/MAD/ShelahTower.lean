import InfinitaryCombinatorics.MAD.ScheduledEscape
import InfinitaryCombinatorics.MAD.Bookkeeping

/-!
# Continuum recursion with moving tests

A chosen address is fresh against extensions, not only against
equality. Consequently every earlier test of an old tag remains
unchanged even at a limit. No regularity of the continuum is
needed.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants

def family (B : Set (Set ℕ)) (H : Set Tag) := B ∪ Tag.carrier '' H

structure Next (σ : Scheme) (B : Set (Set ℕ)) (H : Set Tag) (X : Set ℕ) (t : Tag) : Prop where
  inf : t.carrier.Infinite
  orth : t.carrier ∈ Orthogonal (family B H)
  read : Follows σ H t
  fresh : FreshAt H t.path t.stop
  pays : ¬ InIdeal (family B H) X → t.carrier ⊆ X

variable {B : Set (Set ℕ)} {H : Set Tag} {σ : Scheme}
    {f : CIndex → Tag} {q : CIndex → Set ℕ} {i : CIndex}

theorem choose_next (hb : R0.AlmostDisjoint B) (hc : B.Countable)
    (v : Sound σ (family B H) H) (h : #H < 𝔠) (X : Set ℕ) :
    ∃ t, Next σ B H X t := by
  by_cases w : InIdeal (family B H) X
  · have u := ideal_proper_of_infinite_ad (A := family B H)
      ⟨hb.1.mono subset_union_left,v.ad⟩
    obtain ⟨t,_,m,o,r,l⟩ := scheduled_escape hc (Subset.refl _) v h u
    exact ⟨t,m,o,r,l,fun b => (b w).elim⟩
  obtain ⟨t,s,m,o,r,l⟩ := scheduled_escape hc (Subset.refl _) v h w
  exact ⟨t,m,o,r,l,fun _ => s⟩

private theorem sound_ad (hb : ADFamily B) (S : Set CIndex)
    (closed : ∀ {j k}, j ∈ S → k < j → k ∈ S)
    (prev : ∀ j ∈ S, Next σ B (f '' Iio j) (q j) (f j)) :
    ADFamily (family B (f '' S)) := by
  have e (T : Set CIndex) :
      family B (f '' T) = B ∪ (fun j => (f j).carrier) '' T := by
    rw [family,image_image]
  have many (j) (h : j ∈ S) :
      ADFamily (insert (f j).carrier (family B (f '' Iio j))) := by
    have wf : WellFounded ((· < ·) : CIndex → CIndex → Prop) := wellFounded_lt
    induction j using wf.induction with
    | ind j ih =>
      apply ad_insert_orthogonal _ (prev j h).inf (prev j h).orth
      rw [e]
      apply ad_past _ hb
      intro k l
      rw [← e]
      exact ih k l (closed h l)
  rw [e]
  apply ad_past _ hb
  intro j t
  rw [← e]
  exact many j t

theorem sound_past (hb : ADFamily B)
    (prev : ∀ j < i, Next σ B (f '' Iio j) (q j) (f j)) :
    Sound σ (family B (f '' Iio i)) (f '' Iio i) := by
  have ad := sound_ad hb (Iio i) (fun l z => lt_trans z l) prev
  have diff {j k} (hj : j < k) (hk : k < i) : (f k).carrier ≠ (f j).carrier := by
    have t := (prev k hk).orth _ (Or.inr
      (mem_image_of_mem Tag.carrier (mem_image_of_mem f (show j ∈ Iio k from hj))))
    intro e
    rw [← e,inter_self] at t
    exact (prev k hk).inf t
  have fresh {j k} (hj : j < k) (hk : k < i) :
      (f k).stop ≤ (f j).stop → ¬ Agree (f j).path (f k).path (f k).stop :=
    (prev k hk).fresh (f j) (mem_image_of_mem _ (show j ∈ Iio k from hj))
  refine ⟨ad,fun _ m => Or.inr (mem_image_of_mem _ m),?_,?_,?_⟩
  · rintro _ ⟨j,l,rfl⟩ _ ⟨k,r,rfl⟩ e
    rcases lt_trichotomy j k with t | t | t
    · exact (diff t r e.symm).elim
    · rw [t]
    · exact (diff t l e).elim
  · rintro _ ⟨j,l,rfl⟩ _ ⟨k,r,rfl⟩ e d
    rcases lt_trichotomy j k with t | t | t
    · exact (fresh t r e.ge (fun m s => d m (s.trans_le e.ge))).elim
    · rw [t]
    · exact (fresh t l e.le (fun m s => (d m s).symm)).elim
  · rintro _ ⟨j,l,rfl⟩ u z
    have stable (m) (d : m < u) :
        Terminal (f '' Iio j) (f j).path m = Terminal (f '' Iio i) (f j).path m := by
      apply Subset.antisymm
      · rintro _ ⟨t,a,b,c,x⟩
        exact ⟨t,image_mono (Iio_subset_Iio l.le) a,b,c,x⟩
      rintro x ⟨_,⟨k,r,rfl⟩,e,s,t⟩
      rcases lt_trichotomy k j with a | a | a
      · exact ⟨f k,mem_image_of_mem _ (show k ∈ Iio j from a),e,s,t⟩
      · subst k
        exact ((d.trans z).ne e.symm).elim
      · subst m
        exact (fresh a r (d.trans z).le (fun n b => (s n b).symm)).elim
    have w := (prev j l).read u z
    rwa [← cut_congr σ (f '' Iio j) (f j).path (fun _ _ => rfl) stable]

theorem scheme_extension (σ : Scheme) (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A := by
  classical
  obtain ⟨_,⟨i₀,_⟩,_⟩ := σ.split B hb.2 _ (ideal_proper_of_infinite_ad hb)
  letI : Inhabited SIndex := ⟨i₀⟩
  obtain ⟨q,s⟩ := continuum_schedule (Set ℕ) (by simp only [mk_set,mk_nat,two_power_aleph0,le_refl])
  have pick (i : CIndex) (g : CIndex → Tag) :
      ∃ t, Sound σ (family B (g '' Iio i)) (g '' Iio i) → Next σ B (g '' Iio i) (q i) t := by
    by_cases h : Sound σ (family B (g '' Iio i)) (g '' Iio i)
    · obtain ⟨t,p⟩ := choose_next hb hc h
        (mk_image_le.trans_lt (show #(Iio i) < 𝔠 from lt_ord.mp (Ordinal.typein_lt_self i))) (q i)
      exact ⟨t,fun _ => p⟩
    · exact ⟨⟨∅,default,fun _ => ∅⟩,fun e => (h e).elim⟩
  let dummy : Tag := ⟨∅,default,fun _ => ∅⟩
  let before (i : CIndex) (g : ∀ j, j < i → Tag) := fun j => if h : j < i then g j h else dummy
  let f := wellFounded_lt.fix (C := fun _ : CIndex => Tag)
    fun i g => (pick i (before i g)).choose
  have prev (i) : Next σ B (f '' Iio i) (q i) (f i) := by
    have wf : WellFounded ((· < ·) : CIndex → CIndex → Prop) := wellFounded_lt
    induction i using wf.induction with
    | ind i ih =>
      let g := before i (fun j _ => f j)
      have eq : f i = (pick i g).choose := WellFounded.fix_eq _ _ _
      have hist : g '' Iio i = f '' Iio i := by
        apply Set.EqOn.image_eq
        intro j l
        exact dif_pos (show j < i from l)
      have ok : Sound σ (family B (g '' Iio i)) (g '' Iio i) := by
        rw [hist]
        exact sound_past hb.2 ih
      have a : Next σ B (g '' Iio i) (q i) (f i) := by
        rw [eq]
        exact (pick i g).choose_spec ok
      rwa [hist] at a
  let A := family B (f '' univ)
  have h := sound_ad hb.2 univ (f := f) (fun _ _ => mem_univ _) (fun j _ => prev j)
  refine ⟨A,subset_union_left,⟨hb.1.mono subset_union_left,h⟩,?_⟩
  intro X hx
  obtain ⟨i,rfl⟩ := s X
  have sub : family B (f '' Iio i) ⊆ A :=
    union_subset_union_right _ (image_mono (image_mono (subset_univ _)))
  exact ⟨(f i).carrier,Or.inr (mem_image_of_mem _ (mem_image_of_mem f (mem_univ i))),
    (prev i).pays (fun z => hx (ideal_grow sub z))⟩

end InfinitaryCombinatorics.MADTheory.ShelahPlate
