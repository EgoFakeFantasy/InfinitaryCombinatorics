import InfinitaryCombinatorics.PCF.SmoothTails
import InfinitaryCombinatorics.PCF.ContinuousCuts

/-!
# Closed and smooth supports via cuts

For a fixed collection of sections the coordinates recoverable from a given
coordinate form a transitive family. They are PCF-closed when every section
is simultaneously a least bound for the initial segments of the local scales.
The smallness estimate needs just one section in the collection above a
fixed section, not a bound on the size of the collection.

This is a product argument for the closure and smoothness requirements of
Shelah, Sh:430, Claim 6.7. The club envelope above a normal path is chosen
coordinatewise least to turn eventual domination into actual recovery.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {δ κ : Cardinal.{u}}
  {J : I → Ideal I}
  {s : ∀ j, PointwiseStrictScale (frame a (J j)) (length (a j))}
  {j : I} {S : Set I} {x y : Point (a j)} {c d : Section a}

/-- Agreement on any positive part recovers the index of the cut. -/
theorem LeastAt.eq_of_agree (hc : LeastAt s j x c) (hd : LeastAt s j y d)
    (hS : ¬(J j).Small (· ∈ S)) (he : ∀ i ∈ S, c i = d i) : x = y := by
  have one {x y : Point (a j)} {c d : Section a}
      (hc : LeastAt s j x c) (hd : LeastAt s j y d)
      (he : ∀ i ∈ S, c i = d i) (h : x < y) : False := by
    have hle := hc.2 ((s j).seq x) (fun _ hz => (s j).increasing hz)
    apply hS
    apply (J j).subset_small ((J j).eventually_and hle (hd.1 x h))
    intro i hi hi'
    have hcd : d i ≤ (s j).seq x i := (he i hi).symm.le.trans hi'.1
    exact hi'.2.2 hcd
  exact le_antisymm (le_of_not_gt (one hd hc (fun i hi => (he i hi).symm)))
    (le_of_not_gt (one hc hd he))

/-- Coordinates determined by j on the collection V. -/
def determined (V : Set (Section a)) (j : I) : Set I :=
  {i | ∀ c ∈ V, ∀ d ∈ V, c j = d j → c i = d i}

theorem determined_trans {V : Set (Section a)} {i j : I} (h : i ∈ determined V j) :
    determined V i ⊆ determined V j :=
  fun _ hk c hc d hd he => hk c hc d hd (h c hc d hd he)

theorem determined_closed (hr : ∀ i, (a i).IsRegular)
    (hJ : ∀ i S, OnSupport a S (a i) → ¬(J i).Small (· ∈ S))
    {V : Set (Section a)} (hv : ∀ c ∈ V, ∀ i, LeastAt s i (c i) c)
    (j : I) : pcfClosure a (determined V j) = determined V j := by
  refine Subset.antisymm ?_ (subset_pcfClosure hr _)
  intro i hi c hc d hd he
  exact (hv c hc i).eq_of_agree (hv d hd i) (hJ i _ hi)
    (fun _ hk => hk _ hc _ hd he)

/-- No cardinality assumption on V. Any one point of V above the chosen
seed forces all the determination sets to be small in the successor ideals. -/
theorem determined_bound (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (V : Set (Section a)) :
    ∃ seed : Section a, ∀ c ∈ V, (∀ i, seed i < c i) →
      ∀ j, (belowIdeal a (Order.succ (a j))).Small (· ∈ (determined V j)) := by
  classical
  let empty : Section a := fun i => Classical.choice (point_nonempty (hr i))
  let g (j : I) (z : Point (a j)) :=
    if h : ∃ c ∈ V, c j = z then h.choose else empty
  choose v hv using fun j => progressive_directed hr hp _ _
    ((mk_ord_toType _).trans_lt (Order.lt_succ (a j))) (g j)
  obtain ⟨seed,hseed⟩ := section_bound hr hp v
  refine ⟨seed,fun c hc h j => ?_⟩
  have hz : g j (c j) ∈ V ∧ g j (c j) j = c j := by
    unfold g
    rw [dif_pos (show ∃ d ∈ V, d j = c j from ⟨c,hc,rfl⟩)]
    exact (show ∃ d ∈ V, d j = c j from ⟨c,hc,rfl⟩).choose_spec
  apply (belowIdeal a _).subset_small (hv j (c j))
  intro i hi hi'
  exact ((hseed j i).trans (h i)).not_ge
    ((hi _ hz.1 _ hc hz.2).symm.le.trans hi'.1)

/-- A club envelope with a minimality clause. If **one** normal path
is bounded everywhere by c, its envelope is bounded by c as well. -/
theorem tight_club_envelope (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hi : #I < δ) (hp : ∀ i, δ < a i) (f : Point κ → Section a) :
    ∃ e : Point κ → Section a, ∀ q (w : Point δ → Point κ), ContinuousCut w q →
      (∃ D : Set (Point δ), IsClub D ∧ ∀ t ∈ D, ∀ i, f (w t) i < e q i) ∧
      ∀ c : Section a, (∀ t i, f (w t) i < c i) → ∀ i, e q i ≤ c i := by
  classical
  obtain ⟨b,hb⟩ := club_envelope hr hd hu hp f
  let bounds (q : Point κ) (i : I) (z : Point (a i)) :=
    ∀ w : Point δ → Point κ, ContinuousCut w q →
      ∃ D : Set (Point δ), IsClub D ∧ ∀ t ∈ D, f (w t) i < z
  have ne (q : Point κ) (i : I) : {z | bounds q i z}.Nonempty := by
    refine ⟨b q i,fun w hw => ?_⟩
    obtain ⟨D,hD,hlt⟩ := hb q w hw
    exact ⟨D,hD,fun t ht => hlt t ht i⟩
  choose e he hmin using fun q i => wellFounded_lt.has_min _ (ne q i)
  refine ⟨e,fun q w hw => ⟨?_,?_⟩⟩
  · choose D hD hlt using fun i => he q i w hw
    have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
    refine ⟨_,IsClub.iInter (hco.trans_ne hu.ne') (by simpa only [lift_id,hco] using hi)
      hD,fun t ht i => hlt i t (mem_iInter.mp ht i)⟩
  intro c hc i
  apply le_of_not_gt
  apply hmin q i
  intro v hv
  have hrange := isClub_range_of_isNormal_of_isCofinal hw.into.1 hw.into.2
  refine ⟨_,isClub_preimage_of_isNormal_of_isCofinal hv.into.1 hv.into.2
    ((hv.cof hd).trans_ne hu.ne') hrange,?_⟩
  rintro t ⟨s,hs⟩
  have eq : w s = v t := congrArg Subtype.val hs
  rw [← eq]
  exact hc s i

/-- Two earlier sections may specify a unary operation. For the two
stages witnessing the readout, the continuous history is eventually
closed under that operation at the cut. The operation is fixed as
a function of the pair before the history is built. -/
theorem simultaneous_read_with_history (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hi : #I < δ) (hp : ∀ i, δ < a i)
    (s : ∀ j, PointwiseStrictScale (frame a (J j)) (length (a j))) :
    ∃ e : ∀ j, Point (a j) → Section a, ∀ op : Section a → Section a → Section a → Section a,
      ∃ v w c : Section a,
        (∃ r : Point δ → Section a,
          (∀ i, ContinuousCut (fun t => r t i) (c i)) ∧
          ∃ t₀, ∀ t ≥ t₀, ∀ i, op v w (r t) i < c i) ∧
        (∀ j, LeastAt s j (c j) c) ∧
        (∀ j, (J j).Eventually fun i => v i < (s j).seq (w j) i) ∧
        ∀ j i, v i < (s j).seq (w j) i → e j (c j) i = c i := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  let row (j : I) : Point (a j) → Section a := (s j).seq
  choose e he using fun j => tight_club_envelope hr hd hu hi hp (row j)
  refine ⟨e,fun op => ?_⟩
  choose rn hrank using fun v : Section a => fun j => (s j).cofinal v
  let rank : Section a → Section a := rn
  choose b hb using fun v : Section a => section_bound hr (fun i => hi.trans (hp i))
    (fun j => (s j).seq (v j))
  choose g hg using fun (t : Point δ) (z : Iio t → Section a) v w =>
    section_bound hr (fun i => (initial_small t).trans (hp i)) (fun y => op (z y) v w)
  choose d hd' using fun (t : Point δ) (z : Iio t → Section a) w =>
    section_bound hr (fun i => (initial_small t).trans (hp i)) (fun y => g t z (z y) w)
  let F (t : Point δ) (z : Iio t → Section a) (v : Section a) (i : I) : Point (a i) :=
    max (rank v i) (max (b v i) (d t z v i))
  obtain ⟨r,c,hc,hstep⟩ := continuous_history hr hd hp F
  have above (t : Point δ) (i : I) : F t (fun z => r z.val) (r t) i < c i := by
    obtain ⟨u,hu⟩ := exists_gt t
    exact (hstep t u hu i).trans ((hc i).lt u)
  have below (j : I) (t : Point δ) (i : I) : row j (r t j) i < c i :=
    (hb (r t) j i).trans ((le_max_left _ _).trans_lt
      ((le_max_right _ _).trans_lt (above t i)))
  have least (j : I) : LeastAt s j (c j) c := by
    constructor
    · intro y hy
      obtain ⟨t,ht⟩ := (hc j).cofinal y hy
      apply (J j).eventually_mono ((s j).increasing ht)
      intro i h
      have hlt := (show row j y i ≤ row j (r t j) i from h.1).trans_lt (below j t i)
      exact ⟨hlt.le,hlt.not_ge⟩
    intro g hg
    obtain ⟨t,ht⟩ := ContinuousCut.catch_below hd hi hc g
    have hgt := hg (rank (r t) j) ((le_max_left _ _).trans_lt (above t j))
    apply (J j).eventually_mono ((J j).eventually_and (hrank (r t) j) hgt)
    intro i h
    exact le_of_not_gt fun hn => (ht t le_rfl i hn).not_ge
      ((show r t i ≤ (s j).seq (rank (r t) j) i from h.1).trans h.2.1)
  choose D hD hlt using fun j => (he j _ _ (hc j)).1
  choose p hcatch using fun j => ContinuousCut.catch_below hd hi hc (e j (c j))
  obtain ⟨t,ht⟩ := strict_bound hd hi p
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hclub := IsClub.iInter (hco.trans_ne hu.ne') (by simpa only [lift_id,hco] using hi) hD
  obtain ⟨u,hut⟩ := exists_gt t
  obtain ⟨z,hz,huz⟩ := hclub.isCofinal u
  have htz := hut.trans_le huz
  refine ⟨r t,r z,c,?_,least,fun j => ?_,fun j i h => ?_⟩
  · obtain ⟨q,hq⟩ := exists_gt z
    refine ⟨r,hc,q,fun y hy i => ?_⟩
    have hzy := hq.trans_le hy
    let a₀ : Iio y → Section a := fun x => r x.val
    exact ((hg y a₀ (r z) (r y) ⟨t,htz.trans hzy⟩ i).trans
      (hd' y a₀ (r y) ⟨z,hzy⟩ i)).trans
        ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (above y i)))
  · have hrz : rank (r t) j < r z j := (le_max_left _ _).trans_lt (hstep t z htz j)
    apply (J j).eventually_mono
      ((J j).eventually_and (hrank (r t) j) ((s j).increasing hrz))
    exact fun i h => (show r t i ≤ (s j).seq (rank (r t) j) i from h.1).trans_lt
      (lt_of_le_not_ge h.2.1 h.2.2)
  · refine le_antisymm ((he j _ _ (hc j)).2 c (below j) i) (le_of_not_gt fun hn => ?_)
    exact (hcatch j t (ht j).le i hn).not_ge (h.trans (hlt j z (mem_iInter.mp hz j) i)).le

/-- For each pair of stages, a possible request is attached *before*
forming the chain. There is a chain with a simultaneous least bound
whose coordinates are read on the actual strict comparison sets of
two stages, and whose cut clears that pair's request. -/
theorem simultaneous_read (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hi : #I < δ) (hp : ∀ i, δ < a i)
    (s : ∀ j, PointwiseStrictScale (frame a (J j)) (length (a j))) :
    ∃ e : ∀ j, Point (a j) → Section a, ∀ seed : Section a → Section a → Section a,
      ∃ v w c : Section a, (∀ i, seed v w i < c i) ∧
        (∀ j, LeastAt s j (c j) c) ∧
        (∀ j, (J j).Eventually fun i => v i < (s j).seq (w j) i) ∧
        ∀ j i, v i < (s j).seq (w j) i → e j (c j) i = c i := by
  obtain ⟨e,he⟩ := simultaneous_read_with_history hr hd hu hi hp s
  refine ⟨e,fun seed => ?_⟩
  obtain ⟨v,w,c,⟨_,_,t,ht⟩,h⟩ := he (fun v w _ => seed v w)
  exact ⟨v,w,c,ht t le_rfl,h⟩

/-- Simultaneously closed and smooth generators above any uncountable
regular cut strictly separating the index size from the factors. -/
theorem closed_smooth_above (hr : ∀ i, (a i).IsRegular)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hi : #I < δ) (ha : ∀ i, δ < a i) :
    ∃ B, SmoothOn a a B ∧ ∀ j, pcfClosure a (B j) = B j := by
  classical
  have hp (i : I) : #I < a i := hi.trans (ha i)
  obtain ⟨A,hA⟩ := closed_generators_for hr hp a
  let J (j : I) := (belowIdeal a (a j)).localize (· ∈ (A j))
  have sc (j) : Nonempty (PointwiseStrictScale (frame a (J j)) (length (a j))) :=
    (carries_iff hr hp (hr j) _).mpr (hA j).1.small
  let s (j) := Classical.choice (sc j)
  obtain ⟨e,he⟩ := simultaneous_read hr hd hu hi ha s
  let V (v w : Section a) : Set (Section a) :=
    {c | (∀ j, LeastAt s j (c j) c) ∧
      ∀ j i, v i < (s j).seq (w j) i → e j (c j) i = c i}
  choose seed hseed using fun v w => determined_bound hr hp (V v w)
  obtain ⟨v,w,c,hlt,hc,hvw,heq⟩ := he seed
  have hsmall := hseed v w c ⟨hc,heq⟩ hlt
  have gen (j) : Generates a (a j) (determined (V v w) j) := by
    apply (hA j).1.replace _ (hsmall j)
    apply (belowIdeal a (a j)).subset_small (hvw j)
    intro i h
    refine ⟨fun hh => h.2 ?_,h.1⟩
    intro x hx y hy eq
    rw [← hx.2 j i hh,← hy.2 j i hh,eq]
  have pos (j S) : OnSupport a S (a j) → ¬(J j).Small (· ∈ S) :=
    (support_test hr hp (hA j).1).mp
  exact ⟨_,SmoothOn.of_transitive hr hp gen (fun _ _ h => determined_trans h),
    determined_closed hr pos (V := V v w) (s := s) (fun _ h => h.1)⟩

/-- Restriction to a final segment of the factors preserves closure
in the reverse direction, since no low label occurs on that segment. -/
theorem closed_tail_image (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {B : Set {i | δ < a i}} (h : pcfClosure (fun i => a i.val) B = B) :
    pcfClosure a (Subtype.val '' B) = Subtype.val '' B := by
  refine Subset.antisymm ?_ (subset_pcfClosure hr _)
  intro i hi
  let T := {i | δ < a i}
  have r : OnSupport (fun k : T => a k.val) B (a i) :=
    (onSupport_image_local Subtype.val hr B (fun k _ =>
      (mk_set_le _).trans_lt ((mk_set_le _).trans_lt (hp k.val)))).mp hi
  obtain ⟨k,hk⟩ := ((possible_restrict_iff (fun k : T => hr k.val) B).mpr r).lower
    (fun k => hr k.val.val)
  let l : T := ⟨i,(show δ < a k.val.val from k.val.property).trans_le hk⟩
  exact ⟨l,h.subset (show l ∈ pcfClosure (fun k : T => a k.val) B from r),rfl⟩

/-- Shelah's closed smooth generators (Sh:430, Claim 6.7), on the original
labels. Only progressivity is required. The index map may repeat labels. -/
theorem closed_smooth_generators (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) :
    ∃ B, SmoothOn a a B ∧ ∀ j, pcfClosure a (B j) = B j := by
  classical
  let δ := Order.succ (max #I ℵ₀)
  have hd : δ.IsRegular := isRegular_succ (le_max_right _ _)
  have hi : #I < δ := Order.lt_succ_of_le (le_max_left _ _)
  have hu : ℵ₀ < δ := Order.lt_succ_of_le (le_max_right _ _)
  have hl : (range a ∩ Iic δ).Finite := by
    cases finite_or_infinite I with
    | inl hf => exact (Set.finite_range a).inter_of_left _
    | inr hinf =>
      apply (Set.finite_singleton δ).subset
      rintro _ ⟨⟨i,rfl⟩,hle⟩
      have he : δ = Order.succ #I := by simp only [δ,max_eq_left (aleph0_le_mk I)]
      exact mem_singleton_iff.mpr (le_antisymm hle (he.trans_le (Order.succ_le_of_lt (hp i))))
  let T := {i | δ < a i}
  obtain ⟨C,hC,hclosed⟩ := closed_smooth_above (a := fun i : T => a i.val)
    (fun i => hr _) hd hu ((mk_set_le T).trans_lt hi) (fun i => i.property)
  let B (j) := if h : j ∈ T then Subtype.val '' C ⟨j,h⟩ else {i | a i ≤ a j}
  have gen (j) : Generates a (a j) (B j) := by
    unfold B
    split
    · rename_i hj
      apply Generates.extend_support hr hp (hC.generates ⟨j,hj⟩)
      exact (belowIdeal a _).subset_small
        (finite_values_small hr hp hl (fun _ h => h.2.trans_lt hj))
        (fun _ h => ⟨mem_range_self _,Set.mem_Iic.mpr (le_of_not_gt h)⟩)
    · rename_i hj
      exact initial_generator hr hp (hl.subset
        (inter_subset_inter_right _ (Iic_subset_Iic.mpr (le_of_not_gt hj))))
  refine ⟨B,SmoothOn.of_transitive hr hp gen ?_,fun j => ?_⟩
  · intro i j hij
    by_cases hj : j ∈ T
    · simp only [B,dif_pos hj] at hij
      obtain ⟨k,hk,rfl⟩ := hij
      simp only [B,dif_pos k.property,B,dif_pos hj]
      exact image_mono (hC.transitive _ k k hk rfl)
    · simp only [B,dif_neg hj] at hij
      rw [show B j = {i | a i ≤ a j} from dif_neg hj]
      exact fun k hk => ((gen i).le hr hk).trans hij
  · refine Subset.antisymm ?_ (subset_pcfClosure hr _)
    by_cases hj : j ∈ T
    · simp only [B,dif_pos hj]
      exact (closed_tail_image hr hp (hclosed ⟨j,hj⟩)).subset
    intro i h
    have hle := (below_iff_onSupport hr).mp (gen j).small _ h
    simp only [B,dif_neg hj]
    exact Order.lt_succ_iff.mp hle

/-- The closure clause may be indexed by **all** spectral labels as in
Sh:430, 6.7(γ), with smoothness on a as in 6.7(β). This last condition
does not impose smoothness at a label outside the original range. -/
theorem closed_smooth_extension (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ∃ C : Cardinal.{u} → Set I, (∀ τ, Generates a τ (C τ)) ∧
      (∀ τ, pcfClosure a (C τ) = C τ) ∧
      ∀ i j, i ∈ C (a j) → C (a i) ⊆ C (a j) := by
  classical
  obtain ⟨B,hb,hc⟩ := closed_smooth_generators hr hp
  have ex (τ : Cardinal.{u}) : ∃ S, Generates a τ S ∧ pcfClosure a S = S ∧
      ∀ i, a i = τ → S = B i := by
    by_cases h : τ ∈ range a
    · obtain ⟨j,rfl⟩ := h
      exact ⟨B j,hb.generates j,hc j,fun i hi => hb.label_eq hr hp hi.symm⟩
    obtain ⟨D,hD⟩ := closed_generators_for hr hp (fun _ : PUnit.{u+1} => τ)
    exact ⟨D PUnit.unit,(hD PUnit.unit).1,(hD PUnit.unit).2.1,fun i hi => (h ⟨i,hi⟩).elim⟩
  choose C hg hclosed he using ex
  refine ⟨C,hg,hclosed,fun i j => ?_⟩
  rw [he _ i rfl,he _ j rfl]
  exact fun h => hb.transitive j i i h rfl

end InfinitaryCombinatorics.PCF
