import InfinitaryCombinatorics.PCF.SeparatedProducts
import InfinitaryCombinatorics.PCF.ApproachLadders
import InfinitaryCombinatorics.PCF.Diversity
import InfinitaryCombinatorics.Partitions.ErdosRado

/-!
# Cutting a separated product at any prescribed large cardinal

Abraham–Magidor, Cardinal Arithmetic, Lemma 8.13. We keep positive
segments at every coordinate. Greedy colouring of the well-founded
relation replaces the free set step; the antichain estimate is the
pair Erdős–Rado theorem.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y : Type u} {a : I → Cardinal.{u}} {J : Ideal I}
  {σ L : Cardinal.{u}} {g : Section a}

/-- The sharp power-set bound, without a strong limit above the index. -/
theorem history_bound_power (hi : ℵ₀ ≤ #I) (f : Y → Section a)
    (h : ∀ x y, x ≠ y → ∃ i, f y i < f x i) : #Y ≤ 2 ^ #I := by
  classical
  by_contra! hh
  letI : Nonempty I := mk_ne_zero_iff.mp (aleph0_pos.trans_le hi).ne'
  let e : Point #Y ≃ Y := (Cardinal.eq.mp (mk_ord_toType #Y)).some
  have coord (x y : Point #Y) : ∃ i, x < y → f (e y) i < f (e x) i := by
    by_cases ht : x < y
    · obtain ⟨i,hf⟩ := h (e x) (e y) (e.injective.ne ht.ne)
      exact ⟨i,fun _ => hf⟩
    · exact ⟨Classical.arbitrary I,fun h => (ht h).elim⟩
  choose k hk using coord
  let c : PairColoring (Point #Y) I :=
    ⟨fun x y => k (min x y) (max x y),fun x y => by dsimp only; rw [min_comm,max_comm]⟩
  obtain ⟨H,i,hH,hc⟩ := PairPartition.erdosRado hi le_rfl (hh.trans_eq (mk_ord_toType _).symm) c
  obtain ⟨q,hq,hm⟩ := ladder_in_set ((hi.trans (Order.lt_succ _).le).trans_eq hH.symm)
  letI := point_nonempty isRegular_aleph0.{u}
  letI := Cardinal.noMaxOrder (le_refl (ℵ₀ : Cardinal.{u}))
  obtain ⟨_,⟨x,rfl⟩,hmin⟩ := wellFounded_lt.has_min (range (fun t => f (e (q t)) i))
    (range_nonempty _)
  obtain ⟨y,hy⟩ := exists_gt x
  have he := hc (q x) (hm x) (q y) (hm y) (hq hy).ne
  change k (min _ _) (max _ _) = i at he
  rw [min_eq_left (hq hy).le,max_eq_right (hq hy).le] at he
  exact hmin _ (mem_range_self y) (he ▸ hk (q x) (q y) (hq hy))

/-- The supremum is monotone for coordinatewise embeddings off a
negligible set; no injectivity is needed at the discarded coordinates. -/
theorem disagreementNumber_le_of_map {A B : I → Type u} (hj : J.IsProper)
    (e : ∀ i, A i → B i) (he : J.Eventually fun i => Function.Injective (e i)) :
    disagreementNumber J A ≤ disagreementNumber J B := by
  refine ciSup_le' ?_
  intro F
  apply le_disagreementNumber hj (fun x : F.val => fun i => e i (x.val i))
  intro x y hxy
  refine J.subset_small (J.union_small he (F.property x.property y.property
    (fun h => hxy (Subtype.ext h)))) ?_
  intro i h
  exact or_iff_not_imp_left.mpr fun hi => (not_not.mp hi) h

/-- Only the cardinalities of the factors matter. -/
theorem disagreementNumber_congr {A B : I → Type u} (hj : J.IsProper)
    (e : ∀ i, #(A i) = #(B i)) :
    disagreementNumber J A = disagreementNumber J B := by
  let b (i) := (Cardinal.eq.mp (e i)).some
  exact le_antisymm
    (disagreementNumber_le_of_map hj (fun i => b i)
      (J.eventually_of_forall fun i => (b i).injective))
    (disagreementNumber_le_of_map hj (fun i => (b i).symm)
      (J.eventually_of_forall fun i => (b i).symm.injective))

/-- A non-negligible singleton bounds the size of every separated family. -/
theorem disagreementNumber_le_factor {A : I → Type u} {i : I}
    (hi : ¬ J.Small (fun j => j = i)) : disagreementNumber J A ≤ #(A i) := by
  refine ciSup_le' ?_
  intro F
  apply mk_le_of_injective (f := fun g : F.val => g.val i)
  intro x y he
  apply F.property.eq_of_positive
  intro hs
  exact hi (J.subset_small hs (by rintro _ rfl; exact he))

/-- A separated family on a product of initial segments is a diverse
family in the ambient product. -/
theorem ProductSeparated.diverse_segments {F : Set (∀ i, ↥(Iio (g i)))}
    (h : ProductSeparated J F) {e : X ↪ F} :
    Diverse J g (fun x i => ((e x).val i).val) := by
  refine ⟨fun x => J.eventually_of_forall (fun i => ((e x).val i).property),?_⟩
  intro x y hxy
  exact J.subset_small (h (e x).property (e y).property (fun he => hxy
    (e.injective (Subtype.ext he)))) (fun i he => Subtype.ext he)

/-- Convert the old successor-size obstruction to the supremum API. -/
theorem Sparse.number_le (hs : Sparse J g L) :
    disagreementNumber J (fun i => ↥(Iio (g i))) ≤ L := by
  refine ciSup_le' ?_
  intro F
  by_contra! h
  obtain ⟨e⟩ := (Cardinal.le_def (Point (Order.succ L)) F.val).mp
    ((mk_ord_toType _).trans_le (Order.succ_le_of_lt h))
  exact hs ⟨_,F.property.diverse_segments (e := e)⟩

/-- Move rows below the actual bound everywhere, not only modulo J.
Only the exception sets for the two rows under comparison are lost. -/
theorem Diverse.le_number {d : X → Section a} (hd : Diverse J g d)
    (hj : J.IsProper) (hg : ∀ i, (Iio (g i)).Nonempty) :
    #X ≤ disagreementNumber J (fun i => ↥(Iio (g i))) := by
  classical
  let clip (x : X) (i) : Iio (g i) := if h : d x i < g i then ⟨d x i,h⟩
    else ⟨(hg i).choose,(hg i).choose_spec⟩
  apply le_disagreementNumber hj clip
  intro x y hxy
  refine J.subset_small (J.union_small (hd.2 x y hxy)
    (J.eventually_and (hd.1 x) (hd.1 y))) ?_
  intro i he
  apply or_iff_not_imp_right.mpr
  intro hhn
  have hh := not_not.mp hhn
  exact (show d x i = d y i from by
    simpa only [clip,dif_pos hh.1,dif_pos hh.2] using congrArg Subtype.val he)

/-- Read a positive large segment back as an exact product of size L. -/
theorem cut_segments (hj : J.IsProper) (hc : SetIdeal.CompleteBelow J σ) (hu : ℵ₀ < σ)
    (hi : ℵ₀ ≤ #I) (hg : ∀ i, (Iio (g i)).Nonempty) (hL : 2 ^ #I < L)
    (hl : L ≤ disagreementNumber J (fun i => ↥(Iio (g i)))) :
    ∃ b : Section a, (∀ i, b i ≤ g i ∧ (Iio (b i)).Nonempty) ∧
      disagreementNumber J (fun i => ↥(Iio (b i))) = L := by
  classical
  obtain ⟨F,hF,hs,_⟩ := separated_realization hj (hL.trans_le hl)
  obtain ⟨e⟩ := (Cardinal.le_def (Point L) F).mp ((mk_ord_toType _).trans_le
    (hl.trans_eq hF.symm))
  let P (b : Section a) := J.Eventually fun i => b i ≤ g i
  have good : ℵ₀ ≤ #(Point L) :=
    ((hi.trans (cantor #I).le).trans hL.le).trans_eq (mk_ord_toType _).symm
  obtain ⟨b,hb,hs',d,hd⟩ := minimal_diverse_in (P := P) good
    (fun v h => (history_bound_power hi v h).trans (hL.le.trans_eq (mk_ord_toType _).symm))
    (modLT_wf hj hc hu) (fun h h' => J.eventually_mono (J.eventually_and h h')
      (fun i hh => hh.2.le.trans hh.1))
    ⟨g,J.eventually_of_forall (fun _ => le_rfl),_,hs.diverse_segments (e := e)⟩
  let ok (i) := b i ≤ g i ∧ (Iio (b i)).Nonempty
  obtain ⟨x⟩ := mk_ne_zero_iff.mp (aleph0_pos.trans_le good).ne'
  have hok : J.Eventually ok := J.eventually_mono (J.eventually_and hb (hd.1 x))
    (fun i h => ⟨h.1,_,h.2⟩)
  let c (i) := if ok i then b i else g i
  have he : J.Eventually (fun i => c i = b i) :=
    J.eventually_mono hok (fun i h => if_pos h)
  have step (i) : c i ≤ g i ∧ (Iio (c i)).Nonempty := by
    unfold c
    split
    · assumption
    · exact ⟨le_rfl,hg i⟩
  have sc : Sparse J c #(Point L) := by
    rintro ⟨v,hv⟩
    apply hs'
    exact ⟨v,fun z => J.eventually_mono (J.eventually_and (hv.1 z) he)
      (fun i h => h.1.trans_eq h.2),hv.2⟩
  have dc : Diverse J c d := ⟨fun z => J.eventually_mono (J.eventually_and (hd.1 z) he)
    (fun i h => h.1.trans_eq h.2.symm),hd.2⟩
  exact ⟨c,step,le_antisymm (sc.number_le.trans_eq (mk_ord_toType _))
    ((mk_ord_toType _).symm.trans_le (dc.le_number hj (fun i => (step i).2)))⟩

/-- For finite index, cap every coordinate at L. Non-negligible
singletons force the old factors there to have size at least L. -/
theorem disagreementNumber_finite_cut {A : I → Type u} (hj : J.IsProper)
    (hi : #I < ℵ₀) (ha : ∀ i, 0 < #(A i)) (hp : 0 < L)
    (hl : L ≤ disagreementNumber J A) :
    disagreementNumber J (fun i => Point (min L #(A i))) = L := by
  classical
  have atom : ∃ i, ¬ J.Small (fun j => j = i) := by
    by_contra! hs
    exact hj (J.subset_small (complete_aleph0 J hi (fun i => {i}) hs)
      (fun i _ => mem_iUnion.mpr ⟨i,rfl⟩))
  obtain ⟨i,hi'⟩ := atom
  apply le_antisymm ((disagreementNumber_le_factor hi').trans
    ((mk_ord_toType _).trans_le (min_le_left _ _)))
  have step (i) : ∃ e : Point L → Point (min L #(A i)),
      J.Small (fun j => j = i) ∨ Function.Injective e := by
    by_cases hs : J.Small (fun j => j = i)
    · have hn := mk_ne_zero_iff.mp (((lt_min hp (ha i)).trans_eq
        (mk_ord_toType _).symm).ne')
      exact ⟨fun _ => hn.some,Or.inl hs⟩
    · rw [min_eq_left (hl.trans (disagreementNumber_le_factor hs))]
      exact ⟨id,Or.inr Function.injective_id⟩
  choose e he using step
  refine (mk_ord_toType _).symm.trans_le
    (le_disagreementNumber hj (fun x i => e i x) ?_)
  intro x y hxy
  let B (i : I) := {j | j = i ∧ e i x = e i y}
  have hh (i) : J.Small (B i) := by
    rcases he i with h|h
    · exact J.subset_small h (fun _ hx => hx.1)
    · exact J.subset_small J.empty_small (fun _ hx => hxy (h hx.2))
  exact J.subset_small (complete_aleph0 J hi B hh)
    (fun i h => mem_iUnion.mpr ⟨i,rfl,h⟩)

/-- Realize arbitrary factors as initial segments of one larger product. -/
theorem coordinate_segments (A : I → Type u) :
    ∃ r : I → Cardinal.{u}, ∃ g : Section r, ∀ i, #(Iio (g i)) = #(A i) := by
  let r (i) := Order.succ #(A i)
  have ho (i) : (#(A i)).ord < Ordinal.type (α := Point (r i)) (· < ·) :=
    (ord_lt_ord.mpr (Order.lt_succ _)).trans_eq (Ordinal.type_toType _).symm
  let g : Section r := fun i => Ordinal.enum (· < ·) ⟨_,ho i⟩
  have hg (i) : #(Iio (g i)) = #(A i) := by
    exact (Ordinal.card_typein (α := (r i).ord.ToType) (r := LT.lt) (g i)).symm.trans
      ((congrArg Ordinal.card (Ordinal.typein_enum (α := (r i).ord.ToType) LT.lt (ho i))).trans (card_ord _))
  exact ⟨r,g,hg⟩

/-- A prescribed value between the power-set threshold and T is the
exact disagreement number on nonempty initial cardinals, coordinatewise
no larger than the given factors. No regularity of the value is used. -/
theorem exists_disagreement_cut {A : I → Type u} (hj : J.IsProper)
    (hc : SetIdeal.CompleteBelow J σ) (hu : ℵ₀ < σ)
    (hL : 2 ^ #I < L) (hl : L ≤ disagreementNumber J A) :
    ∃ b : I → Cardinal.{u}, (∀ i, 0 < b i ∧ b i ≤ #(A i)) ∧
      disagreementNumber J (fun i => Point (b i)) = L := by
  have hp : 0 < L := (zero_le.trans_lt (cantor #I)).trans hL
  have ha (i : I) : 0 < #(A i) := by
    obtain ⟨F,hF,_⟩ := separated_realization hj (hL.trans_le hl)
    obtain ⟨x⟩ := mk_ne_zero_iff.mp ((hp.trans_le hl).trans_eq hF.symm).ne'
    exact pos_of_ne_zero (mk_ne_zero_iff.mpr ⟨x.val i⟩)
  rcases lt_or_ge #I ℵ₀ with hi|hi
  · exact ⟨_,fun i => ⟨lt_min hp (ha i),min_le_right _ _⟩,
      disagreementNumber_finite_cut hj hi ha hp hl⟩
  obtain ⟨r,g,hg⟩ := coordinate_segments A
  have hn (i) := nonempty_coe_sort.mp (mk_ne_zero_iff.mp ((ha i).trans_eq (hg i).symm).ne')
  obtain ⟨b,hb,he⟩ := cut_segments hj hc hu hi hn hL
    (hl.trans_eq (disagreementNumber_congr hj (fun i => (hg i).symm)))
  refine ⟨fun i => #(Iio (b i)),fun i =>
    ⟨pos_of_ne_zero (mk_ne_zero_iff.mpr (hb i).2.to_subtype),?_⟩,?_⟩
  · exact (mk_le_mk_of_subset (Iio_subset_Iio (hb i).1)).trans_eq (hg i)
  · exact (disagreementNumber_congr hj (fun i => mk_ord_toType #(Iio (b i)))).trans he

/-- Abraham–Magidor 8.13 for ordinal products, with a pointwise cut. -/
theorem ordinal_disagreement_cut {f : I → Ordinal.{u}} (hj : J.IsProper)
    (hc : SetIdeal.CompleteBelow J σ) (hu : ℵ₀ < σ)
    (hL : 2 ^ #I < L) (hl : L ≤ disagreementNumber J (fun i => (f i).ToType)) :
    ∃ b : I → Ordinal.{u}, (∀ i, 0 < b i ∧ b i ≤ f i) ∧
      disagreementNumber J (fun i => (b i).ToType) = L := by
  obtain ⟨b,hb,he⟩ := exists_disagreement_cut hj hc hu hL hl
  exact ⟨fun i => (b i).ord,fun i => ⟨ord_pos.mpr (hb i).1,
    ord_le.mpr ((hb i).2.trans_eq (mk_toType _))⟩,he⟩

end InfinitaryCombinatorics.PCF
