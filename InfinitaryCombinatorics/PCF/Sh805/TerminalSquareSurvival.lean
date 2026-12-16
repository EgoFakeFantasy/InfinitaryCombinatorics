import InfinitaryCombinatorics.PCF.Sh805.TowerNonreflection

/-!
# A fixed enumeration of all regular labels through the square block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

theorem squareCode_regular (h : ℵ₀ ≤ L) (n : ℕ) : (squareCode L n).IsRegular :=
  finStep_regular (h.trans (le_iterate_omegaStep _ _)) _

theorem squareCode_span (L : Cardinal.{u}) (n : ℕ) :
    L < squareCode L n ∧ squareCode L n ≤ omegaSquareStep L := by
  refine ⟨(le_iterate_omegaStep L _).trans_lt (lt_finStep_succ _ _),?_⟩
  have hh : omegaStep^[n.unpair.1+1] L ≤ omegaSquareStep L :=
    le_ciSup (f := fun m : ℕ => omegaStep^[m] L) Cardinal.bddAbove_of_small _
  rw [Function.iterate_succ_apply'] at hh
  exact (finStep_lt_omegaStep _ _).le.trans hh

theorem squareCode_below (h : ℵ₀ ≤ L) (hl : L < μ) (hs : μ.IsSingular)
    (hu : ℵ₀ < μ.ord.cof) (n : ℕ) : squareCode L n < μ := by
  have hx (m : ℕ) : omegaStep^[m] L < μ := by
    induction m with
    | zero => exact hl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      apply (omegaStep_le ih hs).lt_of_ne
      intro he
      have hc := omegaStep_cof_eq (h.trans (le_iterate_omegaStep L m))
      rw [he] at hc
      exact hu.ne' hc
  exact finStep_lt (hx _) hs _

end InfinitaryCombinatorics.PCF

/-!
# One auxiliary array protecting every possible inner square label
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

/-- Slot zero is the original terminal product. Positive slots are
auxiliary coordinates, not the original positive input rows. -/
noncomputable def squareSample (k : Point δ → Cardinal.{u}) (x : Point δ × ℕ) : Cardinal.{u} :=
  match x.2 with
  | 0 => horizontalRow k 0 x.1
  | n+1 => squareCode (k x.1) n

theorem squareSample_regular (h : ∀ j, ℵ₀ ≤ k j) (x : Point δ × ℕ) :
    (squareSample k x).IsRegular := by
  rcases x with ⟨j,_|n⟩
  · exact rowArray_regular h (j,0)
  exact squareCode_regular (h j) n

theorem squareSample_progressive (h : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (x : Point δ × ℕ) : #(Point δ × ℕ) < squareSample k x := by
  have hb : #(Point δ × ℕ) ≤ k x.1 := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
    exact (mul_le_mul' (hp _).le (h _)).trans_eq (mul_eq_self (h _))
  rcases x with ⟨j,_|n⟩
  · exact hb.trans_lt (base_lt_horizontalRow k 0 j)
  exact hb.trans_lt (squareCode_span _ n).1

/-- A high reading is a genuine tail reading of the original
product. It is not asserted to be illegal. -/
def SquareTall (k : Point δ → Cardinal.{u}) (C : Set (Point δ)) (i : Point δ) : Prop :=
  ∃ τ, omegaSquareStep (k i) < τ ∧ AtTail (horizontalRow k 0) C i τ

theorem squareSample_hit (h : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (squareSample k) G)
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    U.Eventually fun j => (j,0) ∈ G τ := by
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular h (j,0)
  have hp' (j) := (hp j).trans (base_lt_horizontalRow k 0 j)
  have hg := (hG.generates τ).comap (fun j => (j,0)) (squareSample_regular h) hp'
  exact (hu.small_or_compl_small _).resolve_left (ultra_generator hr hp' hg hu ht)

end InfinitaryCombinatorics.PCF

/-!
# Finite protection on an original terminal tail, not just a selected support
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

theorem squareTailCover (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k) (hG : JechSystem (squareSample k) G)
    (hi : i ∈ StrictLimitPoints C) (hl : ¬ SquareTall k C i) :
    ∃ a < i, ∃ N : ℕ, ∀ j ∈ C, a < j → j < i →
      ∃ n < N, (j,0) ∈ G (squareCode (k i) n) := by
  classical
  have h (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hi' := isSuccLimit_of_mem_strictLimitPoints_univ (strictLimitPoints_mono (subset_univ C) hi)
  let J := cutWindow (C ∩ Iio i) i hi.1
  let Q (n : ULift.{u} ℕ) (t : Point δ) := (t,0) ∈ G (squareCode (k i) n.down)
  have hex : ∃ A : Finset (ULift.{u} ℕ), J.Eventually (finitePredicateUnion Q A) := by
    by_contra hn
    have hA (A : Finset (ULift.{u} ℕ)) :
        (J.extendBy (finitePredicateUnion Q A)).IsProper := by
      rw [Ideal.extendBy_isProper_iff_not_eventually]
      exact fun h' => hn ⟨A,h'⟩
    obtain ⟨W,hw,hle,hsm⟩ := exists_ultrafilterDual_ideal_extending_family J Q hA
    have hW := (cutWindow.law hw hle (C := C) Subset.rfl).1
    have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular h (j,0)
    obtain ⟨ν,hν,hv⟩ := ultra_tcf_indexed hr hw
    have hgt := hW.lower hc hg hi' (hc.singular hg hi' hu (hk i)) hr
      (base_lt_horizontalRow k 0) hv
    have hle' : ν ≤ omegaSquareStep (k i) := le_of_not_gt fun hx => hl ⟨ν,hx,W,hW,hv⟩
    obtain ⟨n,rfl⟩ := squareCode_of_regular (h i) hν hgt hle'
    exact (hw.small_iff_not_eventually _).mp (hsm ⟨n⟩) (squareSample_hit h hp hG hw hv)
  obtain ⟨A,a,ha,hcover⟩ := hex
  refine ⟨a,ha,A.sup ULift.down + 1,?_⟩
  intro j hj hx hj'
  obtain ⟨n,hn,hn'⟩ := not_not.mp (hcover j ⟨hj,hj'⟩ hx)
  exact ⟨n.down,Nat.lt_succ_of_le (Finset.le_sup (f := ULift.down) hn),hn'⟩

end InfinitaryCombinatorics.PCF

/-!
# Press down a genuine cutoff, then fix a finite menu on one stationary subset
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

theorem ContinuousCut.squareMenu (hw : ContinuousCut w i) (hr : κ.IsRegular)
    (hh : ℵ₀ < κ) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k) (hG : JechSystem (squareSample k) G)
    (hs : ReflectsAt {j ∈ StrictLimitPoints C | ¬ SquareTall k C j} i) :
    ∃ T : Set (Point κ), PcfProject.Stationary T ∧ ∃ a < i, ∃ N : ℕ, ∀ x ∈ T,
      ∀ j ∈ C, a < j → j < w x → ∃ n < N, (j,0) ∈ G (squareCode (k (w x)) n) := by
  classical
  letI := point_nonempty hr
  letI := Cardinal.noMaxOrder hr.aleph0_le
  have hco : Order.cof (Point κ) = κ := (Ordinal.cof_toType _).trans hr.cof_ord
  have hcf := hco.trans_ne hh.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point κ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hh : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} κ)
  have hT := stationary_inter_isClub hcf (hw.reflected hr hs)
    (strictLimitPoints_isClub hcf (show IsCofinal (univ : Set (Point κ)) from
      fun x => ⟨x,mem_univ x,le_rfl⟩))
  have hex (x) (hx : w x ∈ {j ∈ StrictLimitPoints C | ¬ SquareTall k C j} ∧
      x ∈ StrictLimitPoints (univ : Set (Point κ))) :
      ∃ y < x, ∃ N : ℕ, ∀ j ∈ C, w y < j → j < w x →
        ∃ n < N, (j,0) ∈ G (squareCode (k (w x)) n) := by
    obtain ⟨a,ha,N,hN⟩ := squareTailCover hu hk hg hc hG hx.1.1 hx.1.2
    have hlt : ∃ y < x, a < w y := by
      by_contra! hn
      apply ha.not_ge
      apply hw.normal.mem_lowerBounds_upperBounds_of_isSuccLimit
        (isSuccLimit_of_mem_strictLimitPoints_univ hx.2)
      rintro _ ⟨z,hz,rfl⟩
      exact hn z hz
    obtain ⟨y,hy,hy'⟩ := hlt
    exact ⟨y,hy,N,fun j hj hz => hN j hj (hy'.trans hz)⟩
  choose! f hf hf' using hex
  choose! g hg' using hf'
  obtain ⟨a,S,hs',hstat,ha⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
    hcf (smallInitialSegments_ord_toType_of_isRegular hr) hT (f := f) hf
  obtain ⟨N,R,hR,hR',he⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hstat
  refine ⟨R,hR',w a,hw.lt _,N,fun x hx => ?_⟩
  rw [← show f x = a from ha (hR hx),← show g x = N from he hx]
  exact hg' x (hs' (hR hx))

end InfinitaryCombinatorics.PCF

/-!
# A normal-height witness captures one entire inner generator on stationary many cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

theorem ContinuousCut.squareCapture (hw : ContinuousCut w i)
    (hr : κ.IsRegular) (hh : ℵ₀ < κ) (hκ : κ = Order.cof (Iio i))
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k) (hG : JechSystem (squareSample k) G)
    (hlim : Order.IsSuccLimit i) (hT : PcfProject.Stationary T) (n : ℕ) :
    ∃ R ⊆ T, PcfProject.Stationary R ∧ ∃ ν ≤ omegaSquareStep (k i),
      ∀ x ∈ R, G (squareCode (k (w x)) n) ⊆ G ν := by
  have hlt : κ < δ := hκ.trans_lt
    ((Order.cof_le_cardinalMk _).trans_lt (initial_small _))
  have hs := hc.singular hg hlim hu (hk i)
  have hκ' : ℵ₀ < (k i).ord.cof := hh.trans_eq (hκ.trans (hc.cof_eq_at hg hlim).symm)
  have he (ρ) (hρ : ρ < k i) : ∃ x, ∀ y ≥ x, ρ < k (w y) := by
    obtain ⟨j,hj,hj'⟩ := hc i hlim _ hρ
    obtain ⟨x,hx⟩ := hw.cofinal _ hj
    exact ⟨x,fun y hy => hj'.trans (hg (hx.trans_le (hw.normal.strictMono.monotone hy)))⟩
  let b (x) := squareCode (k (w x)) n
  have h (j) := (hu.trans (hk j)).le
  have hb (x) : (b x).IsRegular := squareCode_regular (h _) _
  have hp (x) : κ < b x := (hlt.trans (hk _)).trans (squareCode_span _ _).1
  have hb' (x) : k (w x) < b x ∧ b x < k i ∧ b x ≤ omegaSquareStep (k (w x)) :=
    ⟨(squareCode_span _ _).1,squareCode_below (h _) (hg (hw.lt x)) hs hκ' n,
      (squareCode_span _ _).2⟩
  obtain ⟨W,hW,ht,hns,ν,_,hle,hν⟩ := NormalHeight.square.stationary hr hh
    (hlt.trans (hk i)) hs (fun x => hg (hw.lt x)) (hw.pull_base hg hc) he hb hp
    (fun x _ => hb' x) hT
  let f (x) := (w x,n+1)
  have hp' (x) : #(Point κ) < squareSample k (f x) := (mk_ord_toType κ).trans_lt (hp x)
  have hgen := (hG.generates ν).comap f (squareSample_regular h) hp'
  have ha : W.Eventually (· ∈ (f ⁻¹' G ν)) :=
    (hW.small_or_compl_small _).resolve_left (ultra_generator hb hp' hgen hW hν)
  refine ⟨T ∩ (f ⁻¹' G ν),inter_subset_left,?_,ν,hle,
    fun x hx => hG.transitive ν (f x) hx.2⟩
  by_contra hn
  exact (hW.small_iff_not_eventually _).mp
    (hns _ ((nonstationary_iff_not_stationary _).mpr hn)) (W.eventually_and ht ha)

end InfinitaryCombinatorics.PCF

/-!
# Capture finitely many coded generators on one common stationary subtrace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

/-- Select a new stationary subset for the next code. No
intersection of independently produced stationary sets occurs. -/
theorem ContinuousCut.squareFinite (hw : ContinuousCut w i)
    (hr : κ.IsRegular) (hh : ℵ₀ < κ) (hκ : κ = Order.cof (Iio i))
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k) (hG : JechSystem (squareSample k) G)
    (hlim : Order.IsSuccLimit i) (hT : PcfProject.Stationary T) (N : ℕ) :
    ∃ R ⊆ T, PcfProject.Stationary R ∧ ∀ n < N, ∃ ν ≤ omegaSquareStep (k i),
      ∀ x ∈ R, G (squareCode (k (w x)) n) ⊆ G ν := by
  induction N with
  | zero => exact ⟨T,Subset.rfl,hT,fun _ hn => (Nat.not_lt_zero _ hn).elim⟩
  | succ N ih =>
    obtain ⟨R,hR,hs,ha⟩ := ih
    obtain ⟨R',hR',hs',ν,hle,hx⟩ :=
      hw.squareCapture hr hh hκ hu hk hg hc hG hlim hs N
    refine ⟨R',hR'.trans hR,hs',?_⟩
    intro n hn
    rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl|hlt
    · exact ⟨ν,hle,hx⟩
    obtain ⟨σ,hσ,hm⟩ := ha n hlt
    exact ⟨σ,hσ,fun x ht => hm x (hR' ht)⟩

end InfinitaryCombinatorics.PCF

/-!
# Actual high terminal readings preclude reflection of all low cuts on the same trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

/-- No tower, uniqueness or marked-branch assumption. A single
true high value at the upper cut is enough. -/
theorem SquareTall.local_club (h : SquareTall k C i)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k) (hi : ℵ₀ < Order.cof (Iio i)) :
    ∃ D : Set (Iio i), IsClub D ∧ ∀ j ∈ D, j.val ∈ StrictLimitPoints C → SquareTall k C j.val := by
  classical
  suffices hn : ¬ ReflectsAt {j ∈ StrictLimitPoints C | ¬ SquareTall k C j} i by
    obtain ⟨D,hD,hd⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
    exact ⟨D,hD,fun j hj hl => Classical.byContradiction fun hx => hd j hj ⟨hl,hx⟩⟩
  intro hs
  obtain ⟨τ,hgt,U,hU,ht⟩ := h
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hU.strict_limit)
  have h₀ (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨G,hG⟩ := jech_9_5 (squareSample_regular h₀) (squareSample_progressive h₀ hp)
  obtain ⟨hr,w,hw⟩ := normal_path_to_cut (κ := Order.cof (Iio i)) (i := i) rfl hi
  obtain ⟨T,hT,a,ha,N,hN⟩ := hw.squareMenu hr hi hu hk hg hc hG hs
  obtain ⟨R,hR,hR',hpick⟩ := hw.squareFinite hr hi rfl hu hk hg hc hG hl hT N
  choose! v hv hv' using hpick
  let P (n : ℕ) (j : Point δ) := (j,0) ∈ G (v n)
  have hcover : U.Eventually (finitePredicateUnion P (Finset.range N)) := by
    apply U.eventually_mono (U.eventually_and hU.sites (hU.finalSeg a ha))
    rintro j ⟨⟨hj,hji⟩,haj⟩
    obtain ⟨y,hy⟩ := hw.cofinal j hji
    obtain ⟨x,hx,hle⟩ := stationary_isCofinal hR' y
    obtain ⟨n,hn,ht'⟩ := hN x (hR hx) j hj haj (hy.trans_le (hw.normal.strictMono.monotone hle))
    exact ⟨n,Finset.mem_range.mpr hn,hv' n hn x hx ht'⟩
  obtain ⟨n,hn,he⟩ := hU.ultra.exists_eventually_of_finset_cover (P := P) _ hcover
  let z (j : Point δ) := (j,0)
  have hp' (x) : #(Point δ) < squareSample k x := by
    rcases x with ⟨j,_|n⟩
    · exact (hp j).trans (base_lt_horizontalRow k 0 j)
    exact (hp j).trans (squareCode_span _ n).1
  have hle : τ ≤ v n := hG.tcf_le_of_mem (hU.ultra.pushforward z)
    ((readout_tcf_iff z (squareSample_regular h₀) hp' hU.ultra τ).mpr ht) he
  exact hgt.not_ge (hle.trans (hv n (Finset.mem_range.mp hn)))

end InfinitaryCombinatorics.PCF

/-!
# Stationarily many actual high laws can be placed at countable cofinality
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

theorem stationary_countable_square (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hC : IsClub C) (hs : PcfProject.Stationary {i | SquareTall k C i}) :
    PcfProject.Stationary {i | SquareTall k C i ∧ Order.cof (Iio i) = ℵ₀} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  intro A hA
  have hE := hA.inter hcf (strictLimitPoints_isClub hcf hC.isCofinal)
  obtain ⟨i,hi,ha⟩ := hs _ (strictLimitPoints_isClub hcf hE.isCofinal)
  rcases (aleph0_le_cof_initial ha).eq_or_lt with heq|hgt
  · exact ⟨i,⟨hi,heq.symm⟩,(strictLimitPoints_subset_of_dirSupClosed hE.dirSupClosed ha).1⟩
  obtain ⟨D,hD,hh⟩ := SquareTall.local_club hi hu hk hg hc hgt
  obtain ⟨j,hj,hD',hE'⟩ := countable_stations_reflect hgt _
    (hD.inter hgt.ne' (initial_club_at_accumulation hE ha))
  exact ⟨j.val,⟨hh _ hD' hE'.2,hj⟩,hE'.1⟩

theorem SquareTall.monotone (h : SquareTall k C i) (hs : C ⊆ E) : SquareTall k E i := by
  obtain ⟨τ,hτ,hU⟩ := h
  exact ⟨τ,hτ,hU.mono hs⟩

end InfinitaryCombinatorics.PCF

/-!
# At countable cofinality: a high terminal law or a low actual missing value
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

/-- An alternative on the very same club. The tall law may have a
legal address. In the other case the cap applies to *all* terminal
tail laws there, and one such law actually omits the required range. -/
theorem FiniteRowClub.countable_square_alternative (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hA : IsClub A) :
    ∃ C ⊆ A, IsClub C ∧
      (∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
        ρ ∈ range (fun j => finStep (k j) (n+1))) ∧
      (PcfProject.Stationary {i | SquareTall k C i ∧ Order.cof (Iio i) = ℵ₀} ∨
       PcfProject.Stationary {i | Order.cof (Iio i) = ℵ₀ ∧ ¬ SquareTall k C i ∧
        ∃ U, CutLaw C i U ∧ ∃ τ, TerminalDefect k μ U τ}) := by
  obtain ⟨C,hsub,hC,hpure,hs⟩ :=
    hf.stationary_square_of_failure hm hd hu hk hb hg hc he hw hbad hA
  refine ⟨C,hsub,hC,hpure,?_⟩
  by_cases hh : PcfProject.Stationary {i | SquareTall k C i}
  · exact Or.inl (stationary_countable_square hd hu hk hg hc hC hh)
  obtain ⟨D,hD,hl⟩ := (not_stationary_iff_exists_club_avoids _).mp hh
  right
  apply PcfProject.stationary_mono _ (stationary_inter_isClub
    (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu) hs hD)
  rintro i ⟨⟨_,_,Y,hY,_,_,τ,ht,hn,_,_,U,hU,hv,_,_,hcf,_⟩,hi⟩
  have hU' := hU.enlarge hY
  exact ⟨Classical.byContradiction fun hne =>
    hl i hi ⟨τ,(hcf hne).1,U,hU',hv⟩,hl i hi,U,hU',τ,ht,hn,hv⟩

end InfinitaryCombinatorics.PCF
