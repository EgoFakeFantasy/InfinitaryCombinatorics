import InfinitaryCombinatorics.MAD.TaggedEscape

/-! Raghavan–Steprāns column argument. Give each selected row its own
label. The master label handles only sets meeting each row finitely.
Neither disjointness of the rows nor a label common to the rows is assumed. -/
namespace InfinitaryCombinatorics.MADTheory.WeakTower
open Set Cardinal Invariants SetIdeal

variable {X : SIndex → Set ℕ} {D : Set (Set ℕ)} {M : Set (Batch X)}
  {s : Set ℕ} {w : Word}

theorem refine_rows (R : ℕ → Set ℕ) (hi : ∀ n, (R n).Infinite)
    (hx : ColumnSplitting (range X)) (hc : #M < 𝔠) :
    ∃ (w : Word) (k : ℕ → ℕ) (U : ℕ → Set ℕ), Fresh (labels M) w ∧
      (range k).Infinite ∧ (∀ n, U n ⊆ R (k n)) ∧ (∀ n, (U n).Infinite) ∧
      ∀ i < w.stop, (rowIdeal U).Small (· ∈ side (X i) (w.bit i))ᶜ := by
  have hu : Positive (rowIdeal R) univ := by
    apply (infinite_univ (α := ℕ)).mono
    intro n _
    change (R n ∩ univ).Infinite
    simpa using hi n
  have sp (u) (h : Positive (rowIdeal R) u) :
      ∃ i, ∀ v, Positive (rowIdeal R) (u ∩ side (X i) v) := by
    obtain ⟨_,⟨i,rfl⟩,hs⟩ := hx.refine R u h
    exact ⟨i,hs⟩
  obtain ⟨w,Q,_,hq,hp,small,hw⟩ := fresh_route (rowIdeal R) hu sp (labels_lt hc)
  choose k hk hle using fun n =>
    infinite_tail_point (show {j | (R j ∩ Q n).Infinite}.Infinite from hp n) (n+1)
  let U (n) := R (k n) ∩ Q n
  have hin : (range k).Infinite := by
    intro hf
    obtain ⟨n,hn⟩ := hf.bddAbove
    exact (Nat.not_succ_le_self n) ((hle n).trans (hn (mem_range_self n)))
  refine ⟨w,k,U,hw,hin,fun _ => inter_subset_left,hk,fun i hi' => ?_⟩
  obtain ⟨m,hm⟩ := small i hi'
  let T := side (X i) (w.bit i)
  obtain ⟨r,hr⟩ := (show {j | (R j ∩ (Q m \ T)).Infinite}.Finite from hm).bddAbove
  apply (finite_lt_nat (max m r + 1)).subset
  intro n hn
  have hin' : (U n ∩ Tᶜ).Infinite := hn
  change n < max m r + 1
  by_contra! hge
  have hmn : m ≤ n := by omega
  have hkn := hr (show (R (k n) ∩ (Q m \ T)).Infinite from
    by apply hin'.mono; exact fun _ h => ⟨h.1.1,hq hmn h.1.2,h.2⟩)
  have := hle n
  omega

/-- Select row tails avoiding every short-label obstruction. On sets
meeting each selected row finitely these tails also enforce the master label. -/
theorem trim_rows (st : Stage D M) (hsb : R0.splittingNumber ≤ boundingNumber)
    (hw : Fresh (labels M) w) {U : ℕ → Set ℕ}
    (hi : ∀ n, (U n).Infinite) (ho : ∀ n, U n ∈ Orthogonal (family D M))
    (hh : ∀ i < w.stop, (rowIdeal U).Small (· ∈ side (X i) (w.bit i))ᶜ) :
    ∃ V : ℕ → Set ℕ, (∀ n, V n ⊆ U n) ∧ (∀ n, (V n).Infinite) ∧
      (⋃ n, V n) ∈ Orthogonal (family D M) ∧
      ∀ y ⊆ ⋃ n, V n, (∀ n, (y ∩ V n).Finite) → Follows X w y := by
  let bad (i : Iio w.stop) := (side (X i.val) (w.bit i.val))ᶜ
  let E := short D M w ∪ range bad
  have hlt : #(Iio w.stop) < R0.splittingNumber := lt_ord.mp (Ordinal.typein_lt_self _)
  have hE : #E < boundingNumber := ((mk_union_le _ _).trans_lt
    (add_lt_of_lt aleph0_lt_splittingNumber.le (short_lt st hw)
      (mk_range_le.trans_lt hlt))).trans_le hsb
  have small : ∀ a ∈ E, (rowIdeal U).Small (· ∈ a) := by
    rintro a (ha | ⟨i,rfl⟩)
    · exact finite_empty.subset fun n h => (h (ho n a (short_sub ha))).elim
    · exact hh _ i.property
  obtain ⟨g,hg⟩ := simultaneous_trim hE small
  let V (n) := U n \ Iic (g n)
  let b := ⋃ n, V n
  have early (t) (ht : t ∈ E) (y) (hy : y ⊆ b)
      (hf : ∀ n, (y ∩ t ∩ V n).Finite) : (y ∩ t).Finite := by
    obtain ⟨N,hN⟩ := hg t ht
    apply ((finite_lt_nat N).biUnion (fun n _ => hf n)).subset
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hy hx.1)
    exact mem_iUnion₂.mpr ⟨n,lt_of_not_ge (fun he => hn.2 (hN n he x ⟨hn.1,hx.2⟩)),hx,hn⟩
  have follow (y) (hy : y ⊆ b) (hf : ∀ n, (y ∩ V n).Finite) : Follows X w y := by
    intro i hi'
    exact early (bad ⟨i,hi'⟩) (Or.inr (mem_range_self _)) y hy
      (fun n => (hf n).subset fun _ h => ⟨h.1.1,h.2⟩)
  refine ⟨V,fun _ => diff_subset,fun n => (hi n).diff (finite_le_nat (g n)),?_,follow⟩
  apply avoid_of_short (w := w)
  · exact fun a ha => early a (Or.inl ha) b (Subset.refl _) fun n =>
      (ho n a (short_sub ha)).subset fun _ h => ⟨h.2.1,h.1.2⟩
  · exact fun a ha _ => follow _ inter_subset_left fun n =>
      (ho n a ha).subset fun _ h => ⟨h.2.1,h.1.2⟩

/-- One new member, contained in the union, with infinite hits on infinitely
many requests. The fresh label reserved for transversals need not govern any row. -/
theorem column_escape (st : Stage D M) (hx : PositiveSplitters (range X))
    (hc : ColumnSplitting (range X)) (hsb : R0.splittingNumber ≤ boundingNumber)
    (S : ℕ → Set ℕ) (hs : ∀ n, ¬ InIdeal (family D M) (S n)) :
    ∃ (p : Batch X) (b : Set ℕ), p.members = {b} ∧ Disjoint p.keys (labels M) ∧
      b.Infinite ∧ b ∈ Orthogonal (family D M) ∧ b ⊆ ⋃ n, S n ∧
      {n | (S n ∩ b).Infinite}.Infinite := by
  classical
  choose R hR hi ho l hl hf using fun n => tagged_escape st hx
    (hsb.trans boundingNumber_le_almostDisjointnessNumber) (hs n)
  obtain ⟨w,k,U,hw,hk,hu,ui,hs'⟩ := refine_rows R hi hc st.size
  obtain ⟨V,hv,vi,vo,vf⟩ := trim_rows st hsb hw ui
    (fun n a ha => (ho (k n) a ha).subset fun _ h => ⟨hu n h.1,h.2⟩) hs'
  let b := ⋃ n, V n
  let K := insert w (range l)
  have vb (n) : V n ⊆ b := subset_iUnion V n
  have vs (n) : V n ⊆ S (k n) := ((hv n).trans (hu n)).trans (hR (k n))
  have mark (a) (ha : a ∈ ({b} : Set (Set ℕ))) (y : Set ℕ) (hy : y ⊆ a)
      (yi : y.Infinite) : ∃ z ⊆ y, z.Infinite ∧ ∃ r ∈ K, Follows X r z := by
    rw [mem_singleton_iff.mp ha] at hy
    by_cases hit : ∃ n, (y ∩ V n).Infinite
    · obtain ⟨n,hn⟩ := hit
      exact ⟨_,inter_subset_left,hn,l (k n),mem_insert_of_mem _ (mem_range_self _),
        (hl _).mono (inter_subset_right.trans ((hv n).trans (hu n)))⟩
    exact ⟨y,Subset.refl _,yi,w,mem_insert _ _,vf y hy (fun n =>
      not_infinite.mp fun h => hit ⟨n,h⟩)⟩
  let p : Batch X := ⟨{b},countable_singleton _,K,(countable_range l).insert _,mark⟩
  have dis : Disjoint K (labels M) := by
    apply disjoint_left.mpr
    intro r hr
    rcases mem_insert_iff.mp hr with rfl | ⟨n,rfl⟩
    · exact hw.notMem
    exact (hf n).notMem
  refine ⟨p,b,rfl,dis,(vi 0).mono (vb 0),vo,
    iUnion_subset (fun n => (vs n).trans (subset_iUnion S _)),hk.mono ?_⟩
  rintro _ ⟨n,rfl⟩
  exact (vi n).mono (subset_inter (vs n) (vb n))

end InfinitaryCombinatorics.MADTheory.WeakTower
