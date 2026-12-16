import InfinitaryCombinatorics.PCF.Sh805.OrderedLowCuts

/-!
# Reindexing a strict scale above a prescribed term
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J : Ideal I} {A : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {F : Section A} {g : I → Ordinal.{u}}

theorem interval_tail (ht : τ.IsRegular) (x : Point τ) :
    ∃ f : Point τ → Point τ, StrictMono f ∧ ∀ y, y < f y ∧ x < f y := by
  obtain ⟨p,hp,h⟩ := split_order_skip ht (fun y => max y x)
  have hi : StrictMono p := fun _ _ hy => (max_lt_iff.mp (h _ _ hy)).1
  exact ⟨fun y => p (p y),hi.comp hi,fun y =>
    ⟨(hp y).trans (hp (p y)),(max_lt_iff.mp (h _ _ (hp y))).2⟩⟩

/-- The witnessing sequence consists of actual sections of A. Its
values strictly dominate F and their exact bound is exactly g. -/
def IntervalScale (J : Ideal I) (F : Section A) (g : I → Ordinal.{u})
    (τ : Cardinal.{u}) : Prop :=
  τ.IsRegular ∧ (J.Eventually fun i => g i < (A i).ord) ∧
    ∃ s : Point τ → Section A, OrdinalProduct.Increasing J (ordinalRows s) ∧
      (∀ x, J.Eventually fun i => F i < s x i) ∧ ExactUpper J (ordinalRows s) g

theorem IntervalScale.cof (h : IntervalScale J F g τ) (hj : J.IsProper)
    (hr : ∀ i, (g i).cof.IsRegular) :
    HasTrueCofinality (frame (fun i => (g i).cof) J) (length τ) := by
  obtain ⟨ht,_,s,hi,_,he⟩ := h
  exact he.tcf hj ht hi (fun i => (hr i).aleph0_le)

end InfinitaryCombinatorics.PCF

/-!
# Lifting true cofinality to a specified ordinal endpoint
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J : Ideal I} {A : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {F : Section A} {g : I → Ordinal.{u}}

/-- For each coordinate take a genuine cofinal map, then run those
maps along one true product scale. -/
theorem target_sequence (hj : J.IsProper) (hr : ∀ i, (g i).cof.IsRegular)
    (hc : HasTrueCofinality (frame (fun i => (g i).cof) J) (length τ)) :
    ∃ s : Point τ → I → Ordinal.{u}, OrdinalProduct.Increasing J s ∧
      ExactUpper J s g ∧ ∀ y i, s y i < g i := by
  classical
  let b (i) := (g i).cof
  obtain ⟨p,hp⟩ := row_scale_exists hr hj hc
  choose e hem hec using fun i =>
    fundamental (κ := b i) (T := (g i).ToType) (Ordinal.cof_toType _).symm
  let q (i) (x : Point (b i)) := (Ordinal.ToType.mk.symm (e i x)).val
  have hq (i) : StrictMono (q i) :=
    fun _ _ hxy => Ordinal.ToType.mk.symm.strictMono (hem i hxy)
  let s (y : Point τ) (i) := q i (p y i)
  have hs (y i) : s y i < g i := (Ordinal.ToType.mk.symm (e i (p y i))).property
  refine ⟨s,fun _ _ h => J.eventually_mono (hp.inc h) fun i h' => hq i h',
    ⟨fun y => J.eventually_of_forall (hs y),?_⟩,hs⟩
  intro d hd
  have liftAt (i) : ∃ t : Point (b i), d i < g i → d i ≤ q i t := by
    by_cases hl : d i < g i
    · obtain ⟨_,⟨t,rfl⟩,ht⟩ := hec i (Ordinal.ToType.mk ⟨d i,hl⟩)
      have hle := Ordinal.ToType.mk.symm.monotone ht
      rw [OrderIso.symm_apply_apply] at hle
      exact ⟨t,fun _ => hle⟩
    exact ⟨Classical.choice (point_nonempty (hr i)),fun h => (hl h).elim⟩
  choose f hf using liftAt
  obtain ⟨y,hy⟩ := hp.cofinal f
  exact ⟨y,J.eventually_mono (J.eventually_and hd hy) fun i h =>
    (hf i h.1).trans_lt (hq i h.2)⟩

end InfinitaryCombinatorics.PCF

/-!
# Realization inside the original factors above an arbitrary baseline
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I : Type u} {J : Ideal I} {A : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {F : Section A} {g : I → Ordinal.{u}}

/-- Exact cofinality of the open interval in the original product.
This does not assert that the sequence is a prefix of a given scale. -/
theorem intervalScale_iff (hj : J.IsProper) (hr : ∀ i, (g i).cof.IsRegular)
    (hw : J.Eventually fun i => sectionOrd F i < g i ∧ g i < (A i).ord) :
    IntervalScale J F g τ ↔
      HasTrueCofinality (frame (fun i => (g i).cof) J) (length τ) := by
  classical
  refine ⟨fun h => h.cof hj hr,fun hc => ?_⟩
  have ht := true_length_regular hr hj hc
  obtain ⟨s,hi,he,hs⟩ := target_sequence hj hr hc
  obtain ⟨x,hx⟩ := he.2 (sectionOrd F) (J.eventually_mono hw fun _ h => h.1)
  obtain ⟨f,hf,hbound⟩ := interval_tail ht x
  let d (y : Point τ) (i : I) : Point (A i) :=
    if h : g i < (A i).ord then Ordinal.ToType.mk ⟨s (f y) i,(hs (f y) i).trans h⟩
    else F i
  have hu : J.Eventually fun i => g i < (A i).ord := J.eventually_mono hw fun _ h => h.2
  have hd (y) : J.Eventually fun i => ordinalRows d y i = s (f y) i := by
    apply J.eventually_mono hu
    intro i h
    simp only [ordinalRows,d,dif_pos h,OrderIso.symm_apply_apply]
  refine ⟨ht,hu,d,?_,?_,⟨?_,?_⟩⟩
  · intro y z hyz
    exact J.eventually_mono (J.eventually_and (hd y) (J.eventually_and (hi (hf hyz)) (hd z)))
      fun _ h => h.1.trans_lt (h.2.1.trans_eq h.2.2.symm)
  · intro y
    apply J.eventually_mono (J.eventually_and (hx.trans (hi (hbound y).2)) (hd y))
    intro i h
    exact Ordinal.ToType.mk.symm.lt_iff_lt.mp (show sectionOrd F i < ordinalRows d y i from
      h.1.trans_eq h.2.symm)
  · exact fun y => J.eventually_mono (hd y) fun i h => h.trans_lt (hs (f y) i)
  intro u hu'
  obtain ⟨y,hy⟩ := he.2 u hu'
  exact ⟨y,J.eventually_mono (J.eventually_and (hy.trans (hi (hbound y).1)) (hd y))
    fun _ h => h.1.trans_eq h.2.symm⟩

end InfinitaryCombinatorics.PCF

/-!
# All joint readings as actual cofinalities of original intervals
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (n+1))}
  {F : Section (fun l => finStep (k l) (n+1))}

/-- No change of law in either direction. The factors really are the
original row, replicated across slots, not the smaller cofinalities. -/
theorem OrderedCutAssembly.interval_iff
    (w : OrderedCutAssembly k S i R e x Z H q s F) (hr : CutRowData k μ G C)
    (hk : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hp : P.IsProper) (hl : (K.fubini (innerCutLaw x)).Le (P.pushforward Prod.fst)) :
    HasTrueCofinality (frame (fun p => widthAssigned k R (pairOwner q p)) P) (length τ) ↔
      IntervalScale (A := fun p : Point δ × ℕ => finStep (k p.1) (n+1)) P
        (fun p => F p.1) (jointCutOrdinal Z H q) τ := by
  have hreg (p : Point δ × ℕ) : (jointCutOrdinal Z H q p).cof.IsRegular := by
    rw [show (jointCutOrdinal Z H q p).cof = _ from congrFun (jointCutOrdinal_cof Z H q) p]
    exact (w.data.joint_bounds p).1
  refine (w.read hr hk he hp hl).trans (intervalScale_iff hp hreg ?_).symm
  have hn : P.Eventually fun p => ∀ r, sectionOrd F p.1 < jointCutOrdinal Z H q (p.1,r) ∧
      jointCutOrdinal Z H q (p.1,r) < (finStep (k p.1) (n+1)).ord :=
    hl _ (w.band he)
  exact P.eventually_mono hn fun p h => h p.2

theorem IntervalScale.extend {I : Type u} {A : I → Cardinal.{u}}
    {J L : Ideal I} {F : Section A} {g : I → Ordinal.{u}}
    (p : IntervalScale J F g τ) (h : J.Le L) : IntervalScale L F g τ := by
  obtain ⟨ht,hu,s,hi,hf,he⟩ := p
  letI := point_nonempty ht
  exact ⟨ht,h _ hu,s,fun _ _ hy => h _ (hi hy),fun x => h _ (hf x),he.mono h⟩

end InfinitaryCombinatorics.PCF

/-!
# Strict order between the original interior endpoints
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (n+1))}
  {F : Section (fun l => finStep (k l) (n+1))}

/-- A finite induction at one coordinate, not an intersection of all
positive-slot events. -/
theorem cut_band_lt {d : ℕ → Ordinal.{u}} {r t N : ℕ}
    (hh : ∀ u ≤ N, d u < d (u+1)) (hr : r < t) (ht : t ≤ N) : d r < d t := by
  induction t,hr using Nat.le_induction with
  | base => exact hh r ((Nat.le_succ _).trans ht)
  | succ z hz ih =>
    have h : z ≤ N := (Nat.le_succ _).trans ht
    exact (ih h).trans (hh z h)

theorem OrderedCutAssembly.endpoints
    (w : OrderedCutAssembly k S i R e x Z H q s F)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (r r' : ℕ) (hr : r < r') :
    (K.fubini (innerCutLaw x)).Eventually fun l =>
      jointCutOrdinal Z H q (l,r+1) < jointCutOrdinal Z H q (l,r'+1) ∧
      jointCutOrdinal Z H q (l,r'+1) < jointCutOrdinal Z H q (l,0) := by
  have hE : K.Eventually fun j => j ∈ range e :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  apply K.eventually_mono hE
  intro j hj
  have p := w.ordered j hj
  obtain ⟨z,_,_,hz⟩ := p.bounds
  let L := innerCutLaw x j
  apply L.eventually_mono (L.eventually_and (w.data.cells j hj)
    (L.eventually_and (p.data.sweep.1 r') hz))
  rintro l ⟨⟨hq,_⟩,ht,hl⟩
  have hstep (u) (hu : u ≤ H j l) : Z j u l < Z j (u+1) l := (hl u hu).2.2
  simp only [jointCutOrdinal,hq,min_eq_left (hr.trans ht).le,min_eq_left ht.le]
  exact ⟨cut_band_lt (d := fun u => Z j u l) hstep hr ht.le,
    cut_band_lt (d := fun u => Z j u l) hstep ht le_rfl⟩

end InfinitaryCombinatorics.PCF

/-!
# The terminal and every late outer reading inside one original row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (n+1))}
  {F : Section (fun l => finStep (k l) (n+1))}

/-- These are real interval scales in one original product. The
late horizontal values and the terminal use the same sequence of
inner cuts. -/
theorem OrderedCutAssembly.outer_intervals
    (w : OrderedCutAssembly k S i R e x Z H q s F)
    (p : FirstGapLadder k μ T i t d e c) (ha : ∀ j, ℵ₀ ≤ k j)
    (hj : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    IntervalScale (K.fubini (innerCutLaw x)) F
      (fun l => jointCutOrdinal Z H q (l,0)) (c 0) ∧
    ∀ r, IntervalScale (K.fubini (innerCutLaw x)) F
      (fun l => jointCutOrdinal Z H q (l,d+r+1)) (c (R+r+1)) := by
  let J := K.fubini (innerCutLaw x)
  let v := fun j r l => clipCut (fun u y => (Z j u y).cof) (H j) r l
  have hprop : J.IsProper := (w.data.split hj he).proper_flat
  have step (m : ℕ) (τ : Cardinal.{u})
      (hc : HasTrueCofinality (frame (cutSubstitute v H q (fun _ => m)) J) (length τ)) :
      IntervalScale J F (fun l => jointCutOrdinal Z H q (l,m)) τ := by
    have ht : (fun l => (jointCutOrdinal Z H q (l,m)).cof) =
        cutSubstitute v H q (fun _ => m) :=
      funext fun l => congrFun (jointCutOrdinal_cof Z H q) (l,m)
    have hr (l) : (jointCutOrdinal Z H q (l,m)).cof.IsRegular := by
      rw [show (jointCutOrdinal Z H q (l,m)).cof = _ from congrFun ht l]
      exact (w.data.normalized.bound (fun _ => m) l).1
    exact (intervalScale_iff hprop hr (J.eventually_mono (w.band he) fun _ h => h m)).mpr
      (ht.symm ▸ hc)
  obtain ⟨h₀,h₁⟩ := w.data.normalized.actual p ha hj he
  exact ⟨step 0 _ h₀,fun r => step (d+r+1) _ (h₁ r)⟩

end InfinitaryCombinatorics.PCF

/-!
# A strict common interpolant below the terminal endpoint
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (n+1))}
  {F : Section (fun l => finStep (k l) (n+1))}

open OrdinalProduct

/-- The terminal has true interval cofinality exceeding the size of
the test family. Every such family is bounded strictly inside, by an
actual section of the original row. -/
theorem IntervalScale.insert {I X : Type u} {A : I → Cardinal.{u}}
    {J : Ideal I} {F : Section A} {g : I → Ordinal.{u}}
    (p : IntervalScale J F g τ) (hx : #X < τ)
    (b : X → I → Ordinal.{u}) (hb : ∀ x, LtMod J (b x) g) :
    ∃ y : Section A, (J.Eventually fun i => F i < y i) ∧
      LtMod J (sectionOrd y) g ∧ ∀ x, LtMod J (b x) (sectionOrd y) := by
  obtain ⟨ht,_,s,hi,hf,he⟩ := p
  choose r hr using fun x => he.2 _ (hb x)
  obtain ⟨z,hz⟩ := strict_bound ht hx r
  exact ⟨s z,hf z,he.1 z,fun x => (hr x).trans (hi (hz x))⟩

/-- All preceding specified positive cuts have one common interpolant.
The same section works on every proper extension, so the marked
terminal is *not* the exact bound of this countable chain. -/
theorem OrderedCutAssembly.separator (w : OrderedCutAssembly k S i R e x Z H q s F)
    (p : FirstGapLadder k μ T i t d e c) (ha : ∀ j, ℵ₀ ≤ k j)
    (hj : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    ∃ y : Section (fun l => finStep (k l) (n+1)),
      ∀ U : Ideal (Point δ), U.IsProper → (K.fubini (innerCutLaw x)).Le U →
      (U.Eventually fun l => F l < y l) ∧
      LtMod U (sectionOrd y) (fun l => jointCutOrdinal Z H q (l,0)) ∧
      (∀ r : ℕ, LtMod U (fun l => jointCutOrdinal Z H q (l,r+1)) (sectionOrd y)) ∧
      ¬ ExactUpper U (fun (r : ULift.{u} ℕ) l => jointCutOrdinal Z H q (l,r.down+1))
        (fun l => jointCutOrdinal Z H q (l,0)) := by
  let J := K.fubini (innerCutLaw x)
  let b (r : ℕ) (l : Point δ) := jointCutOrdinal Z H q (l,r+1)
  have hb (r) : LtMod J (b r) (fun l => jointCutOrdinal Z H q (l,0)) :=
    J.eventually_mono (w.endpoints he r (r+1) (Nat.lt_succ_self r)) fun _ h =>
      h.1.trans h.2
  have hh : ℵ₀ < c 0 :=
    (ha i).trans_lt ((finStep_lt_omegaStep (k i) 0).trans
      ((finStep_lt_omegaStep (omegaStep (k i)) 0).trans p.higher))
  have hs : #(ULift.{u} ℕ) < c 0 := by simpa using hh
  obtain ⟨y,hy,hy',hy''⟩ := (w.outer_intervals p ha hj he).1.insert hs
    (fun r => b r.down) (fun r => hb r.down)
  refine ⟨y,fun U hu hl => ⟨hl _ hy,hl _ hy',fun r => hl _ (hy'' ⟨r⟩),?_⟩⟩
  intro hex
  obtain ⟨r,hr⟩ := hex.2 _ (hl _ hy')
  have hyb : LtMod U (b r.down) (sectionOrd y) := hl _ (hy'' r)
  exact hu.not_eventually_false (U.eventually_mono (U.eventually_and hr hyb)
    fun _ h => h.1.not_ge h.2.le)

end InfinitaryCombinatorics.PCF
