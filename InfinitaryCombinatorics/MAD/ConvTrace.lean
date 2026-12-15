import InfinitaryCombinatorics.MAD.ConvLabels

/-!
# A positive fan defeats every proposed reverse map

Given infinitely many rational rows tending to distinct limits, we thin
within each row and then pass to a subsequence of rows. The finite words
on the resulting fan have only countably many infinite visitors. It is
important to thin the whole tail of each row, not just one point of it.
-/

namespace InfinitaryCombinatorics.MADTheory.Conv

open Set Filter Topology Cardinal SetIdeal Forcing Forcing.Sacks

private theorem stableDigit {u : ℕ → Space} {z : Space}
    (h : Tendsto u atTop (𝓝 z)) (j : ℕ) :
    ∀ᶠ k in atTop, u k j = z j :=
  (tendsto_pi_nhds.mp h j).eventually
    ((isOpen_discrete ({z j} : Set Bool)).eventually_mem (mem_singleton _))

private theorem rowMiss {x y : Space} (hne : x ≠ y) (u : ℕ → List Bool)
    (hu : Tendsto (extWord ∘ u) atTop (𝓝 y)) :
    ∀ᶠ n in atTop, PiNat.res x n ∉ range u := by
  obtain ⟨k,d⟩ := Function.ne_iff.mp hne
  obtain ⟨N,hN⟩ := eventually_atTop.mp (stableDigit hu k)
  have early : ∀ᶠ n in atTop, ∀ j ∈ Iio N, (u j).length < n :=
    (eventually_all_finite (finite_Iio N)).mpr fun j _ => eventually_gt_atTop _
  refine ((eventually_gt_atTop k).and early).mono ?_
  rintro n ⟨hn,l⟩ ⟨j,eq⟩
  have ge : N ≤ j := le_of_not_gt fun h =>
    (l j h).ne ((congrArg List.length eq).trans (PiNat.res_length _ _))
  have same : extWord (PiNat.res x n) k = y k := by
    rw [← eq]
    exact hN j ge
  exact d ((PiNat.res_eq_res.mp (extWord_res x n) hn).symm.trans same)

theorem fanSmall (u : ℕ → ℕ → List Bool) (z : ℕ → Space) (y : Space)
    (hr : ∀ j, Tendsto (extWord ∘ u j) atTop (𝓝 (z j)))
    (h : Tendsto z atTop (𝓝 y))
    (hnear : ∀ j k, extWord (u j k) ∈ PiNat.cylinder (z j) j) :
    Sacks.trace.Small (· ∈ (⋃ j, range (u j))) := by
  apply trace_small.mpr
  refine ((countable_range z).insert y).mono ?_
  intro x hx
  by_contra bad
  have xy : x ≠ y := fun e => bad (Or.inl e)
  obtain ⟨d,ne⟩ := Function.ne_iff.mp xy
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((eventually_gt_atTop d).and (stableDigit h d))
  have old : ∀ᶠ n in atTop, ∀ j ∈ Iio M, PiNat.res x n ∉ range (u j) :=
    (eventually_all_finite (finite_Iio M)).mpr fun j _ =>
      rowMiss (fun e => bad (Or.inr ⟨j,e.symm⟩)) _ (hr j)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop d).and old)
  obtain ⟨n,l,m⟩ := hx N
  obtain ⟨j,k,eq⟩ := mem_iUnion.mp m
  have ge : M ≤ j := le_of_not_gt fun lt => (hN n l).2 j lt ⟨k,eq⟩
  have step : extWord (PiNat.res x n) d = z j d := by
    rw [← eq]
    exact hnear j k d (hM j ge).1
  exact ne ((PiNat.res_eq_res.mp (extWord_res x n) (hN n l).1).symm.trans
    (step.trans (hM j ge).2))

/-- Double thinning, with cofinal subsequences in all the retained rows. -/
theorem thinFan (f : ℕ → ℕ → List Bool) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ ∃ g : ℕ → ℕ → ℕ,
      (∀ n, Tendsto (g n) atTop atTop) ∧
      Sacks.trace.Small (· ∈ (⋃ n, range (fun k => f (b n) (g n k)))) := by
  choose z r m t using fun j => CompactSpace.tendsto_subseq (extWord ∘ f j)
  obtain ⟨y,b,mb,tb⟩ := CompactSpace.tendsto_subseq z
  have near (n : ℕ) : ∃ d : ℕ, ∀ k ≥ d,
      extWord (f (b n) (r (b n) k)) ∈ PiNat.cylinder (z (b n)) n :=
    eventually_atTop.mp ((t (b n)).eventually
      ((PiNat.isOpen_cylinder _ _ n).eventually_mem (PiNat.self_mem_cylinder _ n)))
  choose d hd using near
  have inc (n : ℕ) : Tendsto (fun k => d n + k) atTop atTop :=
    tendsto_atTop.mpr fun k => (eventually_ge_atTop k).mono fun _ h =>
      h.trans (Nat.le_add_left _ _)
  let g (n k : ℕ) := r (b n) (d n + k)
  refine ⟨b,mb,g,fun n => (m (b n)).tendsto_atTop.comp (inc n),?_⟩
  exact fanSmall _ (z ∘ b) y (fun n => (t (b n)).comp (inc n)) tb
    (fun n k => hd n _ (Nat.le_add_right _ k))

theorem trace_escape (f : Point → List Bool) :
    ∃ s : Set (List Bool), Sacks.trace.Small (· ∈ s) ∧ ¬ ideal.Small (· ∈ f ⁻¹' s) := by
  have ne : Nonempty (ℕ ↪ Ioo (0 : ℝ) 1) := by
    change #ℕ ≤ #(Ioo (0 : ℝ) 1)
    rw [mk_nat,mk_Ioo_real zero_lt_one]
    exact aleph0_lt_continuum.le
  obtain ⟨a⟩ := ne
  let x (n : ℕ) : Ico (0 : ℝ) 1 := ⟨(a n).val,(a n).property.1.le,(a n).property.2⟩
  obtain ⟨q,lo,hi⟩ := rightApprox
  have limit (n : ℕ) : Tendsto (val ∘ q (x n)) atTop (𝓝 (x n).val) := by
    have up := (tendsto_const_nhds (x := (x n).val)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at up
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
      (fun k => (lo _ k).le) (fun k => (hi _ k).le)
  obtain ⟨b,mb,g,mg,small⟩ := thinFan (fun n => f ∘ q (x n))
  refine ⟨_,small,fun bad => ?_⟩
  obtain ⟨F,hF,sp⟩ := sparse_of_small bad
  have inj : Function.Injective (fun n => (x (b n)).val) :=
    fun _ _ eq => mb.injective (a.injective (Subtype.ext eq))
  apply infinite_range_of_injective inj
  apply hF.subset
  rintro _ ⟨n,rfl⟩
  by_contra out
  let u := q (x (b n)) ∘ g n
  have ht : Tendsto (val ∘ u) atTop (𝓝 (x (b n)).val) := (limit (b n)).comp (mg n)
  have hfin : (range u).Finite := by
    apply ((sp _ out).finite_row ht).subset
    rintro _ ⟨k,rfl⟩
    exact ⟨mem_iUnion.mpr ⟨n,k,rfl⟩,mem_range_self k⟩
  obtain ⟨_,⟨k,rfl⟩,e⟩ := (hfin.image val).isClosed.mem_of_tendsto ht
    (Eventually.of_forall fun k => mem_image_of_mem val (mem_range_self k))
  exact (lo (x (b n)) (g n k)).ne e.symm

theorem trace_not_below : ¬ Katetov Sacks.trace ideal := by
  rintro ⟨f,h⟩
  obtain ⟨s,small,bad⟩ := trace_escape f
  exact bad (h _ small)

theorem strict_trace : KatetovBlass ideal Sacks.trace ∧ ¬ Katetov Sacks.trace ideal :=
  ⟨kb_trace,trace_not_below⟩

end InfinitaryCombinatorics.MADTheory.Conv
