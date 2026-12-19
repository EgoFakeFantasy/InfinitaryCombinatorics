import InfinitaryCombinatorics.PCF.Sh805.CountableTerminalCertificates

/-!
# One ordinary-width ladder for the terminal and the entire late tail
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}
  {D : Set (Iio i)} {a d : ℕ} {S : Set (Point δ)}

theorem StrictBlockLadder.strict_pp (p : StrictBlockLadder k T i a e c) :
    omegaStep (omegaStep (k i)) < pseudopower (k i) :=
  p.higher.trans_le (p.width 0).2

theorem StrictBlockLadder.full (p : StrictBlockLadder k T i a e c) :
    FullRowsOn k ((Ideal.finiteSet ℕ).pushforward e) i a (c 0) := by
  refine ⟨p.actual 0,p.higher,fun m hm => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨c (n+1),(p.late n).2,p.actual (n+1),(p.late n).1⟩

end InfinitaryCombinatorics.PCF

/-!
# A strict stationary two-block obstruction to the terminal transfer
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}
  {D : Set (Iio i)} {a d : ℕ} {S : Set (Point δ)}

/-- Ordinary pp, strictly above the second omega block, on a
stationary set of cuts of countable cofinality. -/
theorem FiniteRowClub.stationary_strict_pp (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    PcfProject.Stationary {i | Order.cof (Iio i) = ℵ₀ ∧ (k i).IsSingular ∧
      (k i).ord.cof = ℵ₀ ∧ omegaStep (omegaStep (k i)) < pseudopower (k i)} := by
  have hS : PcfProject.Stationary (univ : Set (Point δ)) := by
    intro A hA
    obtain ⟨j,hj,_⟩ := hA.isCofinal (point_nonempty hd).some
    exact ⟨j,trivial,hj⟩
  obtain ⟨_,hs⟩ := hf.stationary_strict_ladders hm hd hu hk hb hg hc he hw hbad hS
  apply PcfProject.stationary_mono _ hs
  rintro i ⟨_,hi,hs',hcf,_,_,p⟩
  exact ⟨hi,hs',hcf,p.strict_pp⟩

theorem FiniteRowClub.omega_of_countable_two_block_cap (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hA : IsClub A)
    (hcap : ∀ i ∈ A, Order.cof (Iio i) = ℵ₀ → (k i).IsSingular → (k i).ord.cof = ℵ₀ →
      pseudopower (k i) ≤ omegaStep (omegaStep (k i))) :
    OmegaOneClub k μ := by
  by_contra hn
  obtain ⟨i,⟨hi,hs,hcf,ht⟩,ha⟩ :=
    stationary_meets_club (hf.stationary_strict_pp hm hd hu hk hb hg hc he hw hn) hA
  exact ht.not_ge (hcap _ ha hi hs hcf)

end InfinitaryCombinatorics.PCF

/-!
# Reading a whole late ladder across the first actual gap
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}

/-- The first available base beyond the source omega block.
Addresses of later rows are global: they need not belong to S. -/
structure FirstGapLadder (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (S : Set (Point δ))
    (i t : Point δ) (a : ℕ) (e : ℕ → Point δ) (c : ℕ → Cardinal.{u}) : Prop extends
    StrictBlockLadder k S i a e c where
  later : i < t
  first : IsLeast {j | omegaStep (k i) ≤ k j} t
  address : ∀ n, c (n+1) < μ → ∃ s ≥ t, c (n+1) = finStep (k s) (a+n+1)
  lower : ∀ n, finStep (k t) (a+n+1) ≤ c (n+1)
  large : horizontalRow k 0 t ≤ c 0

theorem StrictBlockLadder.first_gap (p : StrictBlockLadder k T i a e c)
    (h : CutRowData k μ G C) (hs : T ⊆ C) (hy : T ⊆ S)
    (ht : IsLeast {j | omegaStep (k i) ≤ k j} t) :
    FirstGapLadder k μ S i t a e c := by
  have had (n : ℕ) (hn : c (n+1) < μ) : ∃ s ≥ t, c (n+1) = finStep (k s) (a+n+1) := by
    obtain ⟨W,hW,hw⟩ := p.toStationRowLadder.read (n := n+1) (m := a+n+1) (fun _ => rfl)
    obtain ⟨s,he⟩ := h.rows (a+n) _ hn ⟨W,hW.ultra,fun hx =>
      (hW.ultra.small_iff_not_eventually _).mp hx
        (W.eventually_mono hW.sites fun _ hx => hs hx.1),hw⟩
    have he' : finStep (k s) (a+n+1) = c (n+1) := he
    exact ⟨s,ht.2 ((finStep_strictMono_base (a+n+1)).le_iff_le.mp
      ((p.late n).1.trans_eq he'.symm)),he'.symm⟩
  have hlo (n : ℕ) : finStep (k t) (a+n+1) ≤ c (n+1) := by
    rcases lt_or_ge (c (n+1)) μ with hn|hn
    · obtain ⟨s,hst,he⟩ := had n hn
      exact ((finStep_strictMono_base _).monotone (h.strict.monotone hst)).trans_eq he.symm
    exact (finStep_lt (h.below t) h.singular _).le.trans hn
  refine ⟨p.monotone hy,h.strict.lt_iff_lt.mp ((lt_omegaStep _).trans_le ht.1),ht,had,hlo,
    Order.succ_le_of_lt (lt_of_le_of_ne ?_ ?_)⟩
  · by_contra! hx
    obtain ⟨n,hn⟩ := below_omegaStep hx
    exact hn.not_ge ((((finStep_strictMono _).monotone
      (Nat.succ_le_succ (Nat.le_add_left n a))).trans (hlo n)).trans (p.late n).2)
  · intro he
    exact (omegaStep_singular (h.aleph t)).not_isRegular
      (he.symm ▸ (p.toStationRowLadder.regular_over h 0).1)

theorem FirstGapLadder.strict_gap (p : FirstGapLadder k μ S i t a e c) :
    omegaStep (k t) < pseudopower (k i) :=
  (Order.lt_succ _).trans_le (p.large.trans (p.width 0).2)

end InfinitaryCombinatorics.PCF

/-!
# Stationary gap ladders on any prescribed stationary trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}

/-- The same cut has countable cofinality and the ordinary-width
representations for the terminal and every late row. -/
theorem FiniteRowClub.stationary_first_gap (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ S i t a e c} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨a,hs⟩ := hf.stationary_strict_ladders hm hd hu hk hb hg hc he hw hbad
    (stationary_inter_isClub hcf hS H.ambient)
  have hob (j) : omegaStep (k j) < μ := by
    obtain ⟨l,hjl⟩ := exists_gt j
    obtain ⟨x,hx,hlx⟩ := H.club.isCofinal l
    exact (omegaStep_le (hg (hjl.trans_le hlx))
      (hc.singular hg (H.limits _ hx) hu (hk x))).trans_lt (hb x)
  refine ⟨a,PcfProject.stationary_mono ?_ hs⟩
  rintro i ⟨hi,hcf',hsi,hcof,e,c,p⟩
  obtain ⟨l,hl⟩ := he _ (hob i)
  let Z := {j | omegaStep (k i) ≤ k j}
  obtain ⟨t,ht,hmin⟩ := wellFounded_lt.has_min Z ⟨l,hl.le⟩
  exact ⟨strictLimitPoints_mono inter_subset_left hi,hcf',hsi,hcof,t,e,c,
    hm.isSuccLimit.succ_lt (hob t),p.first_gap h inter_subset_right inter_subset_left
      ⟨ht,fun x hx => le_of_not_gt (hmin x hx)⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# The tight endpoint pins every late address to the same omega block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}

theorem FirstGapLadder.tight (p : FirstGapLadder k μ S i t a e c)
    (hcap : pseudopower (k i) ≤ horizontalRow k 0 t) :
    c 0 = horizontalRow k 0 t := le_antisymm ((p.width 0).2.trans hcap) p.large

/-- Discard at most the first slot, so the height is at least two.
A second or later successor cannot be the successor of a singular
limit. No singularity hypothesis on the other base points is used. -/
theorem FirstGapLadder.same_block (p : FirstGapLadder k μ S i t a e c)
    (hk : ∀ j, ℵ₀ ≤ k j) (hg : StrictMono k) (ht : horizontalRow k 0 t < μ)
    (he : c 0 = horizontalRow k 0 t) (n : ℕ) :
    c (n+2) < omegaStep (k t) ∧
      ∃ s ≥ t, c (n+2) = finStep (k s) (a+n+2) ∧ horizontalRow k 0 s = c 0 := by
  have hb := (p.late (n+1)).2.trans_eq he
  obtain ⟨s,hst,hv⟩ := p.address (n+1) (hb.trans_lt ht)
  have hv' : c (n+2) = finStep (k s) (a+n+2) := hv
  have hsing := omegaStep_singular (hk t)
  have hlo : c (n+2) < omegaStep (k t) := by
    refine lt_of_le_of_ne (Order.lt_succ_iff.mp (lt_of_le_of_ne hb ?_)) ?_
    · intro htop
      have hh : Order.succ (finStep (k s) (a+n+1)) = Order.succ (omegaStep (k t)) :=
        (finStep_succ _ _).symm.trans (hv'.symm.trans htop)
      exact hsing.not_isRegular (Order.succ_injective hh ▸ finStep_regular (hk s) (a+n))
    intro hx
    exact hsing.not_isRegular (hv'.symm.trans hx ▸ finStep_regular (hk s) (a+n+1))
  have hst' : k s < omegaStep (k t) :=
    (lt_finStep_succ (k s) (a+n+1)).trans (hv'.symm.trans_lt hlo)
  exact ⟨hlo,s,hst,hv',(congrArg Order.succ (le_antisymm (omegaStep_le hst' hsing)
    (omegaStep_monotone (hg.monotone hst)))).trans he.symm⟩

end InfinitaryCombinatorics.PCF

/-!
# The exact late-height product at the first gap
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}

theorem StationRowLadder.slot_extension {M : ℕ → Point δ → Prop}
    {v : ℕ → Point δ → ℕ} (p : StationRowLadder k S i M v e c)
    (hk : ∀ j, ℵ₀ ≤ k j) (hu : U.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le U)
    (n : ℕ) :
    HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U) (length (c n)) := by
  have hr (l) : (horizontalRow k (v n l) l).IsRegular := rowArray_regular hk (l,v n l)
  have hj : ((Ideal.finiteSet ℕ).pushforward e).IsProper :=
    Ideal.finiteSet_isProper.pushforward _
  have hc := true_length_regular hr hj (p.actual n)
  obtain ⟨f,hf,hco⟩ := (tcf_iff_strict_sequence hr hj hc).mp (p.actual n)
  apply (tcf_iff_strict_sequence hr hu hc).mpr
  refine ⟨f,fun x y hxy => he _ (hf hxy),fun g => ?_⟩
  obtain ⟨x,hx⟩ := hco g
  exact ⟨x,he _ hx⟩

/-- Repetition and reordering of heights are allowed. Only cofiniteness
of arbitrary fixed lower bounds in the chosen ideal is used. -/
theorem FirstGapLadder.height_product (p : FirstGapLadder k μ S i t a e c)
    (hk : ∀ j, ℵ₀ ≤ k j) (hg : StrictMono k) (ht : horizontalRow k 0 t < μ)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (he : c 0 = horizontalRow k 0 t) (hY : #Y ≤ ℵ₀)
    (hK : K.IsProper) (hr : ∀ n, K.Eventually fun y => n ≤ r y) :
    HasTrueCofinality (frame (fun y => c (r y+2)) K) (length (c 0)) := by
  have hj : ((Ideal.finiteSet ℕ).pushforward e).IsProper :=
    Ideal.finiteSet_isProper.pushforward _
  rw [he]
  refine tcf_of_minimal_pp (omegaStep_singular (hk t)) (hw t)
    (hY.trans_lt ((hk t).trans_lt (lt_omegaStep _)))
    (fun y => true_length_regular
      (fun j => rowArray_regular hk (j,aboveSlot a (r y+2) j)) hj (p.actual (r y+2)))
    (fun y => (p.same_block hk hg ht he (r y)).1) hK ?_
  intro ξ hξ
  obtain ⟨n,hn⟩ := below_omegaStep hξ
  exact K.eventually_mono (hr n) fun y hy => hn.trans_le
    (((finStep_strictMono (k t)).monotone (Nat.succ_le_succ
      (hy.trans ((Nat.le_succ _).trans (Nat.le_add_left _ a))))).trans (p.lower (r y+1)))

end InfinitaryCombinatorics.PCF

/-!
# Two true iterated products at the tight gap, calculated independently
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}

/-- The two orders can have unrelated proper inner ideals extending
the indicated tails. We calculate both tcf's rather than identify
the two ideals. -/
theorem FirstGapLadder.two_orders (p : FirstGapLadder k μ S i t a e c)
    (hk : ∀ j, ℵ₀ ≤ k j) (hg : StrictMono k) (ht : horizontalRow k 0 t < μ)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (he : c 0 = horizontalRow k 0 t) (hY : #Y ≤ ℵ₀)
    (hK : K.IsProper) (hr : ∀ n, K.Eventually fun y => n ≤ r y)
    (hu : U.IsProper) (hle : ((Ideal.finiteSet ℕ).pushforward e).Le U)
    {W : Y → Ideal (Point δ)} (hW : ∀ y, (W y).IsProper)
    (hWe : ∀ y, ((Ideal.finiteSet ℕ).pushforward e).Le (W y))
    {L : Point δ → Ideal Y} (hL : ∀ j, (L j).IsProper)
    (hLr : ∀ j n, (L j).Eventually fun y => n ≤ r y) :
    HasTrueCofinality (frame (fun z : Σ _ : Y, Point δ => finStep (k z.2) (a+r z.1+2))
      (sumIdeal K W)) (length (c 0)) ∧
    HasTrueCofinality (frame (fun z : Σ _ : Point δ, Y => finStep (k z.1) (a+r z.2+2))
      (sumIdeal U L)) (length (c 0)) := by
  have hreg (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  have hc0 : (c 0).IsRegular := he.symm ▸ hreg t
  have hh (j y) := finStep_regular (hk j) (a+r y+1)
  have hw' (y) : HasTrueCofinality (frame (fun j => finStep (k j) (a+r y+2)) (W y))
      (length (c (r y+2))) :=
    p.toStationRowLadder.slot_extension hk (hW y) (hWe y) (r y+2)
  have hl (j) : HasTrueCofinality (frame (fun y => finStep (k j) (a+r y+2)) (L j))
      (length (horizontalRow k 0 j)) := by
    refine tcf_of_minimal_pp (omegaStep_singular (hk j)) (hw j)
      (hY.trans_lt ((hk j).trans_lt (lt_omegaStep _))) (hh j)
      (fun _ => finStep_lt_omegaStep _ _) (hL j) ?_
    intro ξ hξ
    obtain ⟨n,hn⟩ := below_omegaStep hξ
    exact (L j).eventually_mono (hLr j n) fun y hy =>
      hn.trans_le ((finStep_strictMono (k j)).monotone (by omega))
  refine ⟨tcf_sumIdeal (a := fun y => c (r y+2))
    (b := fun y j => finStep (k j) (a+r y+2)) hK hW
    (fun y => true_length_regular (fun j => hh j y) (hW y) (hw' y))
    (fun y j => hh j y) hc0 hw' (p.height_product hk hg ht hw he hY hK hr),
    tcf_sumIdeal (a := horizontalRow k 0) (b := fun j y => finStep (k j) (a+r y+2))
      hu hL hreg hh hc0 hl (p.toStationRowLadder.slot_extension hk hu hle 0)⟩

end InfinitaryCombinatorics.PCF

/-!
# Ordinary pp and the first available base in the original sequence
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}

/-- At every cut in the stationary conclusion, either even the first
available terminal value is exceeded, or the actual ladder reads that
value and admits the two-order calculation. -/
theorem FiniteRowClub.ordinary_gap_alternative (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
      ∃ t e c, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ S i t a e c ∧
        omegaStep (k t) < pseudopower (k i) ∧
        (horizontalRow k 0 t < c 0 ∨ (c 0 = horizontalRow k 0 t ∧
          ∀ n, ∃ s ≥ t, c (n+2) = finStep (k s) (a+n+2) ∧ horizontalRow k 0 s = c 0))} := by
  obtain ⟨a,hA⟩ := hf.stationary_first_gap hm hd hu hk hb hg hc he hw hbad hS
  refine ⟨a,PcfProject.stationary_mono ?_ hA⟩
  rintro i ⟨hi,hco,hs,hco',t,e,c,ht,p⟩
  refine ⟨hi,hco,hs,hco',t,e,c,ht,p,p.strict_gap,?_⟩
  rcases p.large.eq_or_lt with heq|hlt
  · exact Or.inr ⟨heq.symm,fun n =>
      (p.same_block (fun j => (hu.trans (hk j)).le) hg ht heq.symm n).2⟩
  exact Or.inl hlt

/-- No test above countable cofinality; ordinary pp, not the
inclusive width of the source prefix. Equality is allowed. -/
theorem FiniteRowClub.omega_of_ordinary_gap (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hA : IsClub A)
    (hgap : ∀ i ∈ A, Order.cof (Iio i) = ℵ₀ → (k i).IsSingular → (k i).ord.cof = ℵ₀ →
      ∀ t, i < t → IsLeast {j | omegaStep (k i) ≤ k j} t →
      pseudopower (k i) ≤ omegaStep (k t)) : OmegaOneClub k μ := by
  by_contra hn
  have hS : PcfProject.Stationary (univ : Set (Point δ)) := by
    intro E hE
    obtain ⟨j,hj,_⟩ := hE.isCofinal (point_nonempty hd).some
    exact ⟨j,trivial,hj⟩
  obtain ⟨_,hs⟩ := hf.stationary_first_gap hm hd hu hk hb hg hc he hw hn hS
  obtain ⟨i,⟨_,hi,hsi,hcf,t,_,_,_,p⟩,ha⟩ := stationary_meets_club hs hA
  exact p.strict_gap.not_ge (hgap i ha hi hsi hcf t p.later p.first)

end InfinitaryCombinatorics.PCF
