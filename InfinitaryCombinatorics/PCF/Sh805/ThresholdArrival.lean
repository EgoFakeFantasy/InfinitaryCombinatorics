import InfinitaryCombinatorics.PCF.Sh805.InnerOrderAlternative
import InfinitaryCombinatorics.PCF.Sh805.ThresholdTransfer

/-!
# The actual height trace, including all its cofinal subsets
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- A true single reading modulo the finite-height ideal, with the
pointwise upper bound on all the chosen heights. -/
structure ReachableHeights (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) (Z : Set ℕ) : Prop where
  cofinal : IsCofinal Z
  cap : ∀ n ∈ Z, c (n+1) ≤ σ
  spectrum : SpectralTrace (fun n : ULift.{u} ℕ => c (n.down+1)) (heightFr Z) σ σ

theorem RowThreshold.reachable (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    ReachableHeights c σ (thresholdHeights e a (G σ)) := by
  refine ⟨z.cofinal p h,?_,z.spectrum p h⟩
  intro n hn
  obtain ⟨W,hw,he⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper.pushforward e)
  exact h.system.tcf_le_of_mem (hw.pushforward _)
    ((raw_height_iff h.aleph h.size hw (fun _ => a+n) _).mpr
      (p.stable W hw he (n+1))) (he _ hn)

theorem ReachableHeights.restrict (r : ReachableHeights c σ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hy : Y ⊆ Z) (hc : IsCofinal Y) : ReachableHeights c σ Y :=
  ⟨hc,fun n hn => r.cap n (hy hn),heightTrace_of_unique (p.late_regular h)
    (p.late_width h) hc fun _ hh => (hh.sub hy).eq_of_trace r.spectrum⟩

end InfinitaryCombinatorics.PCF

/-!
# Low actual row values support an ordinary countable computation
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- A fixed global label below μ cannot survive at unbounded finite
successor depths. This also treats a possible equality with σ. -/
theorem FirstGapLadder.avoid_label (p : FirstGapLadder k μ S i t a e c)
    (ξ : Cardinal.{u}) : ∃ b, ∀ n ≥ b, c (n+1) < μ → c (n+1) ≠ ξ := by
  obtain ⟨b,hb⟩ := uniform_finStep_cross ξ
  refine ⟨b,fun n hn hμ he => ?_⟩
  obtain ⟨s,_,hs⟩ := p.address n hμ
  exact (hb (a+n) (hn.trans (Nat.le_add_left _ _)) (k s)
    (he.symm.trans_lt (hs.trans_lt (finStep_lt_omegaStep _ _)))).ne (he.symm.trans hs)

theorem ReachableHeights.small (r : ReachableHeights c σ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hl : IsCofinal {n ∈ Z | c (n+1) < μ}) :
    SmallOn (fun n : ULift.{u} ℕ => c (n.down+1)) ℵ₀
      {n | n.down ∈ Z ∧ c (n.down+1) < min μ σ} σ := by
  obtain ⟨b,hb⟩ := p.avoid_label σ
  let T := {n ∈ Z | c (n+1) < min μ σ}
  have hc : IsCofinal T := by
    intro m
    obtain ⟨n,⟨hn,hl'⟩,hm⟩ := hl (max m b)
    exact ⟨n,⟨hn,lt_min hl' ((r.cap n hn).lt_of_ne (hb n (le_of_max_le_right hm) hl'))⟩,
      le_of_max_le_left hm⟩
  have hr := r.restrict (Y := T) p h (fun _ hn => hn.1) hc
  obtain ⟨D,hd,he⟩ := exists_ultrafilterDual_ideal_extending _ (heightFr_proper.{u} hc)
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (p.late_regular h) hd
  have heq : ν = σ := HeightHit.eq_of_trace ⟨D,hd,he,ht⟩ hr.spectrum
  refine ⟨_,Subset.rfl,?_,D,hd,?_,heq ▸ ht⟩
  · exact (mk_set_le _).trans (by simp)
  exact fun hs => (hd.small_iff_not_eventually _).mp hs
    (he _ ⟨0,fun _ _ hn hn' => hn' hn⟩)

end InfinitaryCombinatorics.PCF

/-!
# A countably cofinal accumulation of actual labels with the same pseudopower witness
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

structure ReceiverAccumulation (c : ℕ → Cardinal.{u}) (σ χ : Cardinal.{u}) (Z : Set ℕ) : Prop where
  singular : χ.IsSingular
  countable : χ.ord.cof = ℵ₀
  smaller : χ < σ
  represents : Represented χ ℵ₀ σ
  bound : σ ≤ pseudopower χ
  frequent : ∀ ξ < χ, IsCofinal {n ∈ Z | ξ < c (n+1) ∧ c (n+1) < χ}

theorem ReachableHeights.accumulates (r : ReachableHeights c σ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hu : ℵ₀ < μ.ord.cof) (hl : IsCofinal {n ∈ Z | c (n+1) < μ}) :
    ∃ χ, k t < χ ∧ χ < μ ∧ ReceiverAccumulation c σ χ Z := by
  let T := {n : ULift.{u} ℕ | n.down ∈ Z ∧ c (n.down+1) < min μ σ}
  have hs := true_length_regular (p.late_regular h) (heightFr_proper r.cofinal)
    (r.spectrum.2 rfl)
  have he (n : ULift.{u} ℕ) : ℵ₀ < c (n.down+1) := by
    simpa only [mk_uLift,mk_nat,lift_aleph0] using p.late_width h n
  have hm : ℵ₀ < (min μ σ).ord.cof := by
    rcases le_total μ σ with hle|hle
    · rwa [min_eq_left hle]
    obtain ⟨n,hn,_⟩ := r.cofinal 0
    rw [min_eq_right hle,hs.cof_ord]
    exact (he ⟨n⟩).trans_le (r.cap n hn)
  have ht (n : ULift.{u} ℕ) (hn : n ∈ T) : k t < c (n.down+1) ∧ c (n.down+1) < min μ σ :=
    ⟨(lt_finStep_succ _ _).trans_le (p.lower _),hn.2⟩
  obtain ⟨χ,hχ,hχ',hi,hc,hf,hw,hb⟩ :=
    (r.small p h hl).countable_limit (p.late_regular h) he hm (min_le_right _ _) ht
  refine ⟨χ,hχ,(lt_min_iff.mp hχ').1,hi,hc,(lt_min_iff.mp hχ').2,hw,hb,?_⟩
  intro ξ hξ b
  induction b generalizing ξ with
  | zero =>
    obtain ⟨n,hn,hν⟩ := hf.2 ξ hξ
    exact ⟨n.val.down,⟨n.property.1,hn,hν⟩,Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨m,hm',hbm⟩ := ih ξ hξ
    rcases hbm.eq_or_lt with rfl|hlt
    · obtain ⟨n,hn,hn'⟩ := ih _ hm'.2.2
      have hne : b ≠ n := fun heq => (ne_of_lt hn.2.1) (congrArg (fun l => c (l+1)) heq)
      exact ⟨n,⟨hn.1,hm'.2.1.trans hn.2.1,hn.2.2⟩,hn'.lt_of_ne hne⟩
    exact ⟨m,hm',hlt⟩

end InfinitaryCombinatorics.PCF

/-!
# A terminal block forced by an accumulation inside a single omega step
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

def ArrivesInBlock (k : Point δ → Cardinal.{u}) (t : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) (Z : Set ℕ) : Prop :=
  ∃ s ≥ t, σ = horizontalRow k 0 s ∧
    ∀ ξ < omegaStep (k s), IsCofinal {n ∈ Z | ξ < c (n+1) ∧
      ∃ q ≥ t, c (n+1) = finStep (k q) (a+n+1) ∧ omegaStep (k q) = omegaStep (k s)}

theorem ReceiverAccumulation.blocks (r : ReceiverAccumulation c σ χ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) (hy : χ < μ)
    (hgap : ¬ ∀ ξ < χ, omegaStep ξ < χ) : ArrivesInBlock k t a c σ Z := by
  push Not at hgap
  obtain ⟨ξ,hξ,hh⟩ := hgap
  have block (n : ℕ) (hn : ξ < c (n+1)) (hχ : c (n+1) < χ) :
      ∃ q ≥ t, c (n+1) = finStep (k q) (a+n+1) ∧ omegaStep (k q) = χ := by
    obtain ⟨q,hq,he⟩ := p.address n (hχ.trans hy)
    have hx : ξ < omegaStep (k q) := (hn.trans_eq he).trans (finStep_lt_omegaStep _ _)
    have hk : k q < χ := (lt_finStep_succ _ _).trans (he.symm.trans_lt hχ)
    exact ⟨q,hq,he,le_antisymm (omegaStep_le hk r.singular)
      (hh.trans (omegaStep_le hx (omegaStep_singular (h.aleph q))))⟩
  obtain ⟨n,hn,_⟩ := r.frequent ξ hξ 0
  obtain ⟨s,hst,_,he⟩ := block _ hn.2.1 hn.2.2
  have hσ : σ = horizontalRow k 0 s := by
    change σ = Order.succ (omegaStep (k s))
    refine le_antisymm (r.bound.trans_eq ?_) (Order.succ_le_of_lt (he.trans_lt r.smaller))
    exact (congrArg pseudopower he.symm).trans (h.vertical s)
  refine ⟨s,hst,hσ,fun ν hν b => ?_⟩
  obtain ⟨m,hm,hb⟩ := r.frequent (max ξ ν) (max_lt hξ (hν.trans_eq he)) b
  obtain ⟨q,hq,hc,ho⟩ := block m (max_lt_iff.mp hm.2.1).1 hm.2.2
  exact ⟨m,⟨hm.1,(max_lt_iff.mp hm.2.1).2,q,hq,hc,ho.trans he.symm⟩,hb⟩

end InfinitaryCombinatorics.PCF

/-!
# Limit-of-blocks re-entry at an original countably cofinal station
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- The station is an actual member of the input enumeration; it is
not asserted to belong to any particular witnessing club. -/
structure ReceiverReentry (k : Point δ → Cardinal.{u}) (t q : Point δ)
    (a : ℕ) (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) (Z : Set ℕ) : Prop where
  later : t < q
  limit : Order.IsSuccLimit q
  countable : Order.cof (Iio q) = ℵ₀
  jump : omegaSquareStep (k t) ≤ k q
  closed : ∀ ξ < k q, omegaStep ξ < k q
  accumulation : ReceiverAccumulation c σ (k q) Z
  addresses : ∀ j < q, IsCofinal {n ∈ Z | ∃ s ≥ t, j < s ∧ s < q ∧
    c (n+1) = finStep (k s) (a+n+1) ∧ omegaStep (k s) < k q}

theorem ReceiverAccumulation.reentry (r : ReceiverAccumulation c σ χ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) (hx : k t < χ) (hy : χ < μ)
    (hgap : ∀ ξ < χ, omegaStep ξ < χ) : ∃ q, ReceiverReentry k t q a c σ Z := by
  obtain ⟨l,hl⟩ := he χ hy
  obtain ⟨q,hq,hmin⟩ := wellFounded_lt.has_min {j | χ ≤ k j} ⟨l,hl.le⟩
  have hq' : χ ≤ k q := hq
  have ht := h.strict.lt_iff_lt.mp (hx.trans_le hq')
  have ha (j : Point δ) (hj : j < q) (b : ℕ) :
      ∃ n ∈ Z, b ≤ n ∧ ∃ s ≥ t, j < s ∧ s < q ∧
        c (n+1) = finStep (k s) (a+n+1) ∧ omegaStep (k s) < χ := by
    have hj' : k j < χ := lt_of_not_ge fun hn => hmin j hn hj
    obtain ⟨n,⟨hn,hγ,hγ'⟩,hb⟩ := r.frequent _ (hgap _ hj') b
    obtain ⟨s,hs,hs'⟩ := p.address n (hγ'.trans hy)
    have hω : omegaStep (k j) < omegaStep (k s) :=
      (hγ.trans_eq hs').trans (finStep_lt_omegaStep _ _)
    have hl' : k s < χ := (lt_finStep_succ _ _).trans (hs'.symm.trans_lt hγ')
    exact ⟨n,hn,hb,s,hs,lt_of_not_ge fun hn' =>
      hω.not_ge (omegaStep_monotone (h.strict.monotone hn')),
      h.strict.lt_iff_lt.mp (hl'.trans_le hq'),hs',hgap _ hl'⟩
  have hlim : Order.IsSuccLimit q := by
    apply isSuccLimit_of_mem_strictLimitPoints_univ
    refine ⟨⟨_,ht⟩,fun j hj => ?_⟩
    obtain ⟨_,_,_,s,_,hs,hs',_⟩ := ha j hj 0
    exact ⟨s,trivial,hs,hs'⟩
  have hχ : χ = k q := by
    apply le_antisymm hq'
    by_contra! hn
    obtain ⟨j,hj,hj'⟩ := h.continuous q hlim χ hn
    exact hmin j hj'.le hj
  have hstep (m : ℕ) : omegaStep^[m] (k t) < χ := by
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hgap _ ih
  subst χ
  refine ⟨q,ht,hlim,(h.continuous.cof_eq_at h.strict hlim).symm.trans r.countable,
    ciSup_le (fun m => (hstep m).le),hgap,r,fun j hj b => ?_⟩
  obtain ⟨n,hn,hb,hh⟩ := ha j hj b
  exact ⟨n,⟨hn,hh⟩,hb⟩

end InfinitaryCombinatorics.PCF

/-!
# Exact three-way classification on each cofinal subtrace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- If cofinally many actual rows lie below μ, a countable
cofinality must return at a single omega block or a genuine later
input cut. If not, the third case retains all its late values. -/
def ReceiverArrival (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (t : Point δ)
    (a : ℕ) (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) (Z : Set ℕ) : Prop :=
  ArrivesInBlock k t a c σ Z ∨ (∃ q, ReceiverReentry k t q a c σ Z) ∨
    (μ < σ ∧ ∃ b, ∀ n ≥ b, n ∈ Z → μ < c (n+1) ∧ c (n+1) ≤ σ)

theorem ReachableHeights.arrival (r : ReachableHeights c σ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j) : ReceiverArrival k μ t a c σ Z := by
  by_cases hl : IsCofinal {n ∈ Z | c (n+1) < μ}
  · have hδ := (cof_ord_of_cardinal_sequence h.strict h.below he).trans
      ((Ordinal.cof_toType _).trans hd.cof_ord)
    obtain ⟨χ,hχ,hχ',hh⟩ := r.accumulates p h (h.uncountable.trans_eq hδ.symm) hl
    by_cases hc : ∀ ξ < χ, omegaStep ξ < χ
    · exact Or.inr (Or.inl (hh.reentry p h he hχ hχ' hc))
    exact Or.inl (hh.blocks p h hχ' hc)
  have hb : ∃ b, ∀ n ≥ b, n ∈ Z → μ < c (n+1) := by
    by_contra! hn
    apply hl
    intro b
    obtain ⟨n,hl',hn',hle⟩ := hn b
    exact ⟨n,⟨hn',hle.lt_of_ne fun heq =>
      h.singular.not_isRegular (heq ▸ p.late_regular h ⟨n⟩)⟩,hl'⟩
  obtain ⟨b,hb'⟩ := hb
  obtain ⟨n,hn,hn'⟩ := r.cofinal b
  exact Or.inr (Or.inr ⟨(hb' n hn' hn).trans_le (r.cap _ hn),b,
    fun m hm hm' => ⟨hb' m hm hm',r.cap _ hm'⟩⟩)

end InfinitaryCombinatorics.PCF

/-!
# Without a later re-entry, one receiving block is forced on a whole tail
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

def LandsAt (k : Point δ → Cardinal.{u}) (t : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) (n : ℕ) : Prop :=
  ∃ s ≥ t, c (n+1) = finStep (k s) (a+n+1) ∧ horizontalRow k 0 s = σ

def PersistentLanding (k : Point δ → Cardinal.{u}) (t : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) (Z : Set ℕ) : Prop :=
  ∃ b, ∀ n ≥ b, n ∈ Z → LandsAt k t a c σ n

theorem ArrivesInBlock.hit (hb : ArrivesInBlock k t a c σ Y) :
    ∃ n ∈ Y, LandsAt k t a c σ n := by
  obtain ⟨s,_,he,hb'⟩ := hb
  obtain ⟨n,⟨hn,_,q,hq,hc,ho⟩,_⟩ := hb' _ (lt_omegaStep (k s)) 0
  exact ⟨n,hn,q,hq,hc,(congrArg Order.succ ho).trans he.symm⟩

theorem ReachableHeights.rigidity (r : ReachableHeights c σ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j) (hσ : σ ≤ μ) :
    PersistentLanding k t a c σ Z ∨ ∃ q, ReceiverReentry k t q a c σ Z := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  let Y := {n ∈ Z | ¬ LandsAt k t a c σ n}
  have hy : Y ⊆ Z := fun _ hx => hx.1
  have hco : IsCofinal Y := by
    intro b
    by_contra hbad
    exact hn ⟨b,fun n hn' h' => Classical.byContradiction fun hx => hbad ⟨n,⟨h',hx⟩,hn'⟩⟩
  rcases (r.restrict p h hy hco).arrival p h hd he with hb|⟨q,hq⟩|hu
  · obtain ⟨_,hs,hh⟩ := hb.hit
    exact (hs.2 hh).elim
  · have hr := hq.accumulation
    refine ⟨q,hq.later,hq.limit,hq.countable,hq.jump,hq.closed,
      ⟨hr.singular,hr.countable,hr.smaller,hr.represents,hr.bound,?_⟩,?_⟩
    · intro ξ hξ b
      obtain ⟨n,hn,hn'⟩ := hr.frequent _ hξ b
      exact ⟨n,⟨hy hn.1,hn.2⟩,hn'⟩
    intro j hj b
    obtain ⟨n,hn,hn'⟩ := hq.addresses j hj b
    exact ⟨n,⟨hy hn.1,hn.2⟩,hn'⟩
  exact (hu.1.not_ge hσ).elim

end InfinitaryCombinatorics.PCF

/-!
# Sharp landing through the omega-square of the actual receiver
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- The smallness condition is relative to the first receiver,
not the original source station. -/
theorem ReachableHeights.square (r : ReachableHeights c σ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hσ : σ ≤ omegaSquareStep (k t)) : PersistentLanding k t a c σ Z := by
  have hδ := (cof_ord_of_cardinal_sequence h.strict h.below he).trans
    ((Ordinal.cof_toType _).trans hd.cof_ord)
  have hb (m : ℕ) : omegaStep^[m] (k t) < μ := by
    induction m with
    | zero => exact h.below _
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      apply (omegaStep_le ih h.singular).lt_of_ne
      intro heq
      have hc := omegaStep_cof_eq ((h.aleph t).trans (le_iterate_omegaStep (k t) m))
      rw [heq,hδ] at hc
      exact h.uncountable.ne' hc
  rcases r.rigidity p h hd he (hσ.trans (ciSup_le (fun m => (hb m).le))) with hx|⟨q,hq⟩
  · exact hx
  exact (hq.accumulation.smaller.not_ge (hσ.trans hq.jump)).elim

theorem PersistentLanding.receiver (w : PersistentLanding k t a c σ Z)
    (hz : IsCofinal Z) : ∃ s ≥ t, σ = horizontalRow k 0 s := by
  obtain ⟨b,hb⟩ := w
  obtain ⟨n,hn,hn'⟩ := hz b
  obtain ⟨s,hs,_,he⟩ := hb n hn' hn
  exact ⟨s,hs,he.symm⟩

end InfinitaryCombinatorics.PCF

/-!
# Sh:805, Theorem 2.7: the threshold returns at an actual block or a later original cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- The traced subheights need not exhaust all the original heights.
Every cofinal subset retains the same true value, with its own
classification. Neither the target value nor its row addresses are
assumed to be below μ. -/
theorem RowThreshold.arrival (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j) :
    ∃ Z : Set ℕ, ReachableHeights c σ Z ∧
      (∀ Y ⊆ Z, IsCofinal Y → ReachableHeights c σ Y ∧ ReceiverArrival k μ t a c σ Y) ∧
      (σ ≤ μ → PersistentLanding k t a c σ Z ∨ ∃ q, ReceiverReentry k t q a c σ Z) ∧
      (σ ≤ omegaSquareStep (k t) → PersistentLanding k t a c σ Z) := by
  have r := z.reachable p h
  exact ⟨_,r,fun _ hy hc => ⟨r.restrict p h hy hc,(r.restrict p h hy hc).arrival p h hd he⟩,
    r.rigidity p h hd he,r.square p h hd he⟩

theorem FiniteRowClub.stationary_arrival (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c σ Z, FirstGapLadder k μ S i t a e c ∧ RowThreshold k t c σ ∧
          ReachableHeights c σ Z ∧
          (∀ Y ⊆ Z, IsCofinal Y → ReachableHeights c σ Y ∧ ReceiverArrival k μ t a c σ Y) ∧
          (σ ≤ μ → PersistentLanding k t a c σ Z ∨ ∃ q, ReceiverReentry k t q a c σ Z) ∧
          (σ ≤ omegaSquareStep (k t) → PersistentLanding k t a c σ Z) ∧
          ∀ K : Ideal (Point δ), K.IsProper → ((Ideal.finiteSet ℕ).pushforward e).Le K →
            ThresholdStage k i K σ (c 0)} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨a,ha⟩ := hf.stationary_threshold hm hd hu hk hb hg hc he hw hbad hS
  refine ⟨a,PcfProject.stationary_mono ?_ ha⟩
  rintro i ⟨hi,hi',hik,hcf,t,e,c,σ,_,p,_,_,_,z,_,_,hs,_⟩
  obtain ⟨Z,r,hr,hl,hw'⟩ := z.arrival p h hd he
  exact ⟨hi,hi',hik,hcf,t,e,c,σ,Z,p,z,r,hr,hl,hw',hs⟩

end InfinitaryCombinatorics.PCF
