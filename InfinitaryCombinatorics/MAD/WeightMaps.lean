import InfinitaryCombinatorics.MAD.WeightTransfer

/-!
# Exact Katětov and Katětov–Blass tests for two weighted widths

No enumeration of the points or monotonicity of the weights is needed.
For finite-to-one maps the ratio test has to work beyond every prescribed
initial segment of the receiving blocks.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth
open Set Filter

variable {C D : ℕ → Set ℕ} {h g : ℕ → ℕ}

theorem map_of_fits (hc : ∀ n, (C n).Finite) (hd : ∀ j, (D j).Finite)
    (disj : Pairwise (fun i j => Disjoint (D i) (D j)))
    (pos : ∀ n, 0 < h n) (pos' : ∀ j, 0 < g j)
    {k : ℕ} (hk : 0 < k) {N : ℕ → ℕ}
    (req : ∀ j, Fits C h (N j) (k * g j) (D j).ncard) :
    ∃ f : ℕ → ℕ, KatetovMap (weightedWidth C h) (weightedWidth D g) f ∧
      ∀ x, f x = x ∨ ∃ j, x ∈ D j ∧ ∃ n ≥ N j, f x ∈ C n := by
  classical
  choose e loc cap using fun j => (req j).map hc pos (mul_pos hk (pos' j)) (hd j) rfl
  let f (x : ℕ) := if m : ∃ i, x ∈ D i then e m.choose x else x
  have eq {x j} (m : x ∈ D j) : f x = e j x := by
    have some : ∃ i, x ∈ D i := ⟨j,m⟩
    have same : some.choose = j := by_contra fun ne =>
      disjoint_left.mp (disj ne) some.choose_spec m
    unfold f
    rw [dite_eq_left some,same]
  refine ⟨f,?_,?_⟩
  · intro s sm
    obtain ⟨r,b⟩ := (small_iff hc _).mp sm
    apply (small_iff hd _).mpr
    refine ⟨(r+1) * (3*k),fun j => ?_⟩
    have same : f ⁻¹' s ∩ D j = e j ⁻¹' s ∩ D j := by
      ext x
      simp only [mem_inter_iff,mem_preimage]
      by_cases hx : x ∈ D j
      · rw [eq hx]
      · simp [hx]
    rw [same,mul_assoc (r+1),mul_assoc 3]
    exact cap j s r b
  intro x
  by_cases some : ∃ i, x ∈ D i
  · obtain ⟨j,hj⟩ := some
    rw [eq hj]
    exact (loc j x hj).imp_right (fun hit => ⟨j,hj,hit⟩)
  exact Or.inl (dite_eq_right some)


theorem katetov_iff (hc : ∀ n, (C n).Finite) (hd : ∀ j, (D j).Finite)
    (sepC : Pairwise (fun i j => Disjoint (C i) (C j)))
    (sepD : Pairwise (fun i j => Disjoint (D i) (D j)))
    (pos : ∀ n, 0 < h n) (pos' : ∀ j, 0 < g j) :
    Katetov (weightedWidth C h) (weightedWidth D g) ↔
      ∃ k : ℕ, 0 < k ∧ ∀ j, Fits C h 0 (k * g j) (D j).ncard := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨k,hk,cap⟩ := uniform_pullback hc (MADTheory.locallyFinite_of_disjoint sepC)
      pos hd (g := g) (f := f) hf
    refine ⟨2*k,by omega,fun j => ?_⟩
    rw [mul_assoc]
    exact fits_of_test hc sepC (hd j) (f := f)
      (fun s hs => cap s hs j) (fun _ _ _ _ => Nat.zero_le _)
  rintro ⟨k,hk,req⟩
  obtain ⟨f,hf,_⟩ := map_of_fits hc hd sepD pos pos' hk (N := fun _ => 0) req
  exact ⟨f,hf⟩

/-- A finite set on one side only affects finitely many blocks on the other. -/
theorem eventual_cutoff (hc : ∀ n, (C n).Finite)
    (sepD : Pairwise (fun i j => Disjoint (D i) (D j)))
    {f : ℕ → ℕ} (fin : FiniteToOne f) (a : ℕ) :
    ∀ᶠ j in atTop, ∀ x ∈ D j, ∀ n, f x ∈ C n → a ≤ n := by
  have few := fin _ ((finite_Iio a).biUnion fun n _ => hc n)
  obtain ⟨m,bound⟩ := (few.biUnion fun x _ =>
    MADTheory.locallyFinite_of_disjoint sepD x).bddAbove
  filter_upwards [eventually_gt_atTop m] with j hj x hx n hn
  exact le_of_not_gt fun lt => hj.not_ge
    (bound (mem_iUnion₂.mpr ⟨x,mem_iUnion₂.mpr ⟨n,lt,hn⟩,hx⟩))

theorem finite_fibres (hd : ∀ j, (D j).Finite)
    (sepC : Pairwise (fun i j => Disjoint (C i) (C j)))
    {f N : ℕ → ℕ} (lim : Tendsto N atTop atTop)
    (loc : ∀ x, f x = x ∨ ∃ j, x ∈ D j ∧ ∃ n ≥ N j, f x ∈ C n) :
    FiniteToOne f := by
  refine (finiteToOne_iff _).mpr fun z => ?_
  obtain ⟨m,cap⟩ := (MADTheory.locallyFinite_of_disjoint sepC z).bddAbove
  obtain ⟨r,hr⟩ := eventually_atTop.1 (lim.eventually (eventually_gt_atTop m))
  apply (((finite_Iio r).biUnion fun j _ => hd j).insert z).subset
  intro x hx
  change f x = z at hx
  rcases loc x with eq | ⟨j,hj,n,le,mem⟩
  · exact Or.inl (eq.symm.trans hx)
  rw [hx] at mem
  have lt : j < r := lt_of_not_ge fun h => (hr j h).not_ge (le.trans (cap mem))
  exact Or.inr (mem_iUnion₂.mpr ⟨j,lt,hj⟩)

theorem Fits.mono {a b t u m : ℕ} (ok : Fits C h a t m)
    (early : b ≤ a) (more : t ≤ u) : Fits C h b u m := by
  intro r hr hi
  obtain ⟨n,le,low,big⟩ := ok r hr ((Nat.mul_le_mul_left _ more).trans_lt hi)
  exact ⟨n,early.trans le,low.trans more,big⟩

private theorem schedule (pos' : ∀ j, 0 < g j) {k : ℕ} (hk : 0 < k)
    (req : ∀ a, ∀ᶠ j in atTop, Fits C h a (k * g j) (D j).ncard) :
    ∃ t : ℕ, 0 < t ∧ ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      ∀ j, Fits C h (N j) (t * g j) (D j).ncard := by
  classical
  obtain ⟨m,hm⟩ := eventually_atTop.1 (req 0)
  let t := max k ((Finset.range m).sup (fun j => (D j).ncard))
  have le : k ≤ t := le_max_left _ _
  let R (j a : ℕ) := Fits C h a (t * g j) (D j).ncard
  have base (j : ℕ) : R j 0 := by
    rcases le_or_gt m j with late|early
    · exact (hm j late).mono le_rfl (Nat.mul_le_mul_right _ le)
    intro r hr big
    have small : (D j).ncard ≤ t := (Finset.le_sup (f := fun n => (D n).ncard)
      (Finset.mem_range.mpr early)).trans (le_max_right _ _)
    exact (big.not_ge (small.trans ((Nat.le_mul_of_pos_right _ (pos' j)).trans
      (Nat.le_mul_of_pos_left _ hr)))).elim
  refine ⟨t,hk.trans_le le,fun j => Nat.findGreatest (R j) j,tendsto_atTop.2 ?_,fun j =>
    Nat.findGreatest_spec (P := R j) (Nat.zero_le j) (base j)⟩
  intro a
  filter_upwards [eventually_ge_atTop a,req a] with j hj ok
  exact Nat.le_findGreatest (P := R j) hj (ok.mono le_rfl (Nat.mul_le_mul_right _ le))

theorem katetovBlass_iff (hc : ∀ n, (C n).Finite) (hd : ∀ j, (D j).Finite)
    (sepC : Pairwise (fun i j => Disjoint (C i) (C j)))
    (sepD : Pairwise (fun i j => Disjoint (D i) (D j)))
    (pos : ∀ n, 0 < h n) (pos' : ∀ j, 0 < g j) :
    KatetovBlass (weightedWidth C h) (weightedWidth D g) ↔
      ∃ k : ℕ, 0 < k ∧ ∀ a, ∀ᶠ j in atTop, Fits C h a (k * g j) (D j).ncard := by
  constructor
  · rintro ⟨f,fin,hf⟩
    obtain ⟨k,hk,cap⟩ := uniform_pullback hc (MADTheory.locallyFinite_of_disjoint sepC)
      pos hd (g := g) (f := f) hf
    refine ⟨2*k,by omega,fun a => ?_⟩
    filter_upwards [eventual_cutoff hc sepD fin a] with j late
    rw [mul_assoc]
    exact fits_of_test hc sepC (hd j) (f := f) (fun s hs => cap s hs j) late
  rintro ⟨k,hk,req⟩
  obtain ⟨t,ht,N,lim,allj⟩ := schedule pos' hk req
  obtain ⟨f,hf,loc⟩ := map_of_fits hc hd sepD pos pos' ht allj
  exact ⟨f,finite_fibres hd sepC lim loc,hf⟩

end InfinitaryCombinatorics.SetIdeal.weightedWidth
