import InfinitaryCombinatorics.MAD.SacksTight
import InfinitaryCombinatorics.Filters.Reductions
import InfinitaryCombinatorics.Foundations.SmallUnions
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Brendle–Yatabe (2005), Theorem 2.4.5: the trace for Sacks forcing.
Count the branches with infinitely many hits, not the branches in the
closure of the set of labels. The independent argument below uses
countable relative cells and uncountable intersections of open tests. -/
namespace InfinitaryCombinatorics.Forcing.Sacks

open Set Cardinal SetIdeal Invariants

/-- The set of branches that visit W at unboundedly many levels. -/
def visits (W : Set (List Bool)) : Set Space :=
  {x | ∀ m : ℕ, ∃ n ≥ m, PiNat.res x n ∈ W}

def trace : SetIdeal (List Bool) where
  Small W := (visits {w | W w}).Countable
  empty_small := by
    refine countable_empty.mono fun x hx => ?_
    obtain ⟨_,_,h⟩ := hx 0
    exact h
  subset_small := by
    intro W U h l
    apply h.mono
    intro x hx m
    obtain ⟨n,r,hn⟩ := hx m
    exact ⟨n,r,l _ hn⟩
  union_small := by
    intro W U h l
    refine (h.union l).mono fun x hx => ?_
    by_cases a : x ∈ visits {t | W t}
    · exact Or.inl a
    change ¬ ∀ m : ℕ, ∃ n ≥ m, W (PiNat.res x n) at a
    push Not at a
    obtain ⟨M,hM⟩ := a
    refine Or.inr fun m => ?_
    obtain ⟨n,r,hn⟩ := hx (max m M)
    exact ⟨n,(le_max_left _ _).trans r,Or.resolve_left hn (hM n ((le_max_right _ _).trans r))⟩

theorem trace_small {W : Set (List Bool)} :
    trace.Small (· ∈ W) ↔ (visits W).Countable := Iff.rfl

theorem trace_admissible : Admissible trace := by
  constructor
  · exact large (f := id) (fun _ _ m => ⟨m,le_rfl,trivial⟩) Function.injective_id
  intro s
  refine countable_empty.mono fun x hx => ?_
  obtain ⟨n,r,h⟩ := hx (s.length+1)
  have l := congrArg List.length (show PiNat.res x n = s from h)
  rw [PiNat.res_length] at l
  omega

/-- Pass to a clopen presentation and then return to the original
topology; no regularity of arbitrary uncountable sets is assumed. -/
theorem perfect_injection {Y : Set Space} (hY : MeasurableSet Y) (big : ¬ Y.Countable) :
    ∃ f : Space → Space, range f ⊆ Y ∧ Continuous f ∧ Function.Injective f := by
  haveI : PolishSpace Space := by constructor
  obtain ⟨t,le,pol,cl,_⟩ := hY.isClopenable
  obtain ⟨f,hf,c,i⟩ := @IsClosed.exists_nat_bool_injection_of_not_countable Space t pol Y cl big
  refine ⟨f,hf,?_,i⟩
  rw [continuous_def] at c ⊢
  exact fun s hs => c s (le s hs)

/-- Label each cylinder by the largest index certified on the whole
cylinder, subject to the current length budget. The default value
is irrelevant: on every branch certified indices tend to infinity. -/
theorem cylinder_labels {V : ℕ → Set Space} (op : ∀ n, IsOpen (V n))
    (many : ∀ x : Space, ∀ n, ∃ k ≥ n, x ∈ V k) :
    ∃ k : List Bool → ℕ, ∀ x : Space, ∀ m, ∃ N : ℕ, ∀ n ≥ N,
      m ≤ k (PiNat.res x n) ∧ x ∈ V (k (PiNat.res x n)) := by
  classical
  let good (s : List Bool) := {i : ℕ | i ≤ s.length ∧ patch s ⊆ V i}
  have best (s) : ∃ j, ∀ i ∈ good s, i ≤ j ∧ j ∈ good s := by
    by_cases ne : (good s).Nonempty
    · have fin : (good s).Finite := (finite_le_nat _).subset fun _ h => h.1
      obtain ⟨j,mem,h⟩ := fin.exists_maximalFor id _ ne
      exact ⟨j,fun i hi => ⟨le_of_not_gt fun g => g.not_ge (h hi g.le),mem⟩⟩
    exact ⟨0,fun i hi => (ne ⟨i,hi⟩).elim⟩
  choose k hk using best
  refine ⟨k,fun x m => ?_⟩
  obtain ⟨j,ge,h⟩ := many x m
  obtain ⟨d,hd⟩ := Cichon.cylinder_inside (op j) h
  refine ⟨max d j,fun n l => ?_⟩
  have eq : patch (PiNat.res x n) = PiNat.cylinder x n := by
    rw [PiNat.cylinder_eq_res]
    simp only [patch,PiNat.res_length]
  have ok : j ∈ good (PiNat.res x n) := by
    refine ⟨by rw [PiNat.res_length]; exact (le_max_right _ _).trans l,?_⟩
    rw [eq]
    exact (PiNat.cylinder_anti x ((le_max_left _ _).trans l)).trans hd
  obtain ⟨r,t⟩ := hk _ _ ok
  exact ⟨ge.trans r,t.2 (eq.symm ▸ PiNat.self_mem_cylinder x n)⟩

variable {v : ℕ → Algebra} {q : Poset}

/-- The points lying in a relative basic cell that forces digit i. -/
def openHit (q : Poset) (v : ℕ → Algebra) (i : ℕ) :=
  ⋃ u : Cell q, ⋃ _ : cone u.cond ≤ v i, patch u.val

theorem hit_open (i : ℕ) : IsOpen (openHit q v i) :=
  isOpen_iUnion fun u => isOpen_iUnion fun _ => u.clopen.2

def recurrent (q : Poset) (v : ℕ → Algebra) (a : Set ℕ) :=
  q.val ∩ ⋂ n : ℕ, ⋃ i ≥ n, ⋃ _ : i ∈ a, openHit q v i

theorem recurrent_measurable (a : Set ℕ) : MeasurableSet (recurrent q v a) :=
  q.property.1.closed.measurableSet.inter (MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun _ => (hit_open _).measurableSet)

/-- Reading only a countable cover of relative deciding cells suffices
to force infinitely many hits on the original set a. -/
theorem recurrent_forces {a : Set ℕ} {r : Poset} (sub : r.val ⊆ recurrent q v a) :
    cone r ≤ meetValue v a := by
  refine le_iInf fun n => ?_
  let S := {w : ℕ × Cell q // n ≤ w.1 ∧ w.1 ∈ a ∧ cone w.2.cond ≤ v w.1}
  have h : r.val ⊆ ⋃ s : S, s.val.2.cond.val := by
    intro x hx
    obtain ⟨i,ge,hi⟩ := mem_iUnion₂.mp (mem_iInter.mp (sub hx).2 n)
    obtain ⟨hi,mem⟩ := mem_iUnion.mp hi
    obtain ⟨u,t,hu⟩ := mem_iUnion₂.mp mem
    exact mem_iUnion.mpr ⟨⟨(i,u),ge,hi,t⟩,hu,(sub hx).1⟩
  exact (cover (p := r) (v := fun s : S => s.val.2.cond) h).trans (iSup_le fun s =>
    le_iSup_of_le s.val.1 (le_iSup_of_le s.property.1
      (le_inf s.property.2.2 (by simp [checkSubset,s.property.2.1]))))

theorem recurrent_countable {a : Set ℕ} (miss : cone q ≤ finiteOn v a) :
    (recurrent q v a).Countable := by
  by_contra big
  obtain ⟨f,sub,cont,inj⟩ := perfect_injection (recurrent_measurable a) big
  obtain ⟨K,hK,ne,le⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
    (isCompact_range cont).isClosed (large (Subset.refl _) inj)
  let r : Poset := ⟨K,hK,ne⟩
  have l : r ≤ q := fun _ hx => (sub (le hx)).1
  rw [finiteOn_eq] at miss
  exact cone_pos r (bot_unique ((le_inf (recurrent_forces (r := r) (le.trans sub))
    ((cone_mono l).trans miss)).trans inf_compl_eq_bot.le))

/-- The common readout domain is genuinely uncountable. A Boolean
cell cover can miss points (so does not itself give a point cover),
but only countably many on the perfect condition found by fusion. -/
theorem recurrent_uncountable (inf : cone q ≤ infiniteValue v)
    (read : ∀ u : Cell q, ∀ i, cone u.cond ⊓ v i ≠ ⊥ →
      ∃ w : Cell q, w.cond ≤ u.cond ∧ cone w.cond ≤ v i) :
    ¬ (recurrent q v univ).Countable := by
  let U (n : ℕ) := ⋃ i ≥ n, ⋃ _ : i ∈ (univ : Set ℕ), openHit q v i
  let S (n) := {w : Cell q // w.cond.val ⊆ U n}
  let d (n) := ⨆ s : S n, cone s.val.cond
  have hit (n) (u : Cell q) : ∃ w : Cell q, w.cond ≤ u.cond ∧ cone w.cond ≤ d n := by
    obtain ⟨i,h⟩ := compatible_piece (cone_pos u.cond)
      (((cone_mono u.sub).trans inf).trans (iInf_le _ n))
    rw [inf_iSup_eq] at h
    obtain ⟨ge,h⟩ := positive_join h
    obtain ⟨w,le,win⟩ := read u i h
    have sub : w.cond.val ⊆ U n := fun _ hx =>
      mem_iUnion₂.mpr ⟨i,ge,mem_iUnion.mpr ⟨mem_univ _,mem_iUnion₂.mpr ⟨w,win,hx.1⟩⟩⟩
    exact ⟨w,le,le_iSup (fun s : S n => cone s.val.cond) ⟨w,sub⟩⟩
  obtain ⟨r,rq,win⟩ := Cell.realize d hit
  have err (n) : (r.val \ U n).Countable := by
    by_contra big
    have op : IsOpen (U n) := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_iUnion fun _ => hit_open _
    obtain ⟨K,hK,ne,le⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
      (r.property.1.closed.inter op.isClosed_compl) big
    let p : Poset := ⟨K,hK,ne⟩
    have pr : p ≤ r := fun _ hx => (le hx).1
    obtain ⟨t,tp,s,lt⟩ := cone_le_iSup_iff.mp (win n) p pr
    obtain ⟨a,aa,ab⟩ := cone_compat.mp
      (show cone t ⊓ cone s.val.cond ≠ ⊥ from fun e =>
        cone_pos t (bot_unique ((le_inf le_rfl lt).trans_eq e)))
    obtain ⟨x,hx⟩ := a.property.2
    exact (le (tp (aa hx))).2 (s.property (ab hx))
  intro small
  apply uncountable r
  refine (small.union (countable_iUnion err)).mono fun x hx => or_iff_not_imp_right.mpr ?_
  intro h
  exact ⟨rq hx,mem_iInter.mpr fun n => of_not_not fun nh =>
    h (mem_iUnion.mpr ⟨n,hx,nh⟩)⟩

theorem trace_reduction {J : SetIdeal ℕ} {p : Algebra} (pos : p ≠ ⊥)
    (inf : p ≤ infiniteValue v) (miss : ∀ a : Set ℕ, J.Small (· ∈ a) → p ≤ finiteOn v a) :
    Katetov J trace := by
  obtain ⟨_,⟨P,rfl⟩,lp⟩ := cone_dense.2 _ pos
  obtain ⟨q,hq,read⟩ := cell_reading P v
  have co : cone q ≤ p := (cone_mono hq).trans lp
  obtain ⟨f,hf,cont,inj⟩ := perfect_injection (recurrent_measurable _)
    (recurrent_uncountable (co.trans inf) read)
  let V (n) := f ⁻¹' openHit q v n
  have many (x : Space) (n : ℕ) : ∃ k ≥ n, x ∈ V k := by
    obtain ⟨i,ge,h⟩ := mem_iUnion₂.mp (mem_iInter.mp (hf (mem_range_self x)).2 n)
    obtain ⟨_,mem⟩ := mem_iUnion.mp h
    exact ⟨i,ge,mem⟩
  obtain ⟨k,hk⟩ := cylinder_labels (fun i => (hit_open i).preimage cont) many
  refine ⟨k,fun a ha => trace_small.mpr ?_⟩
  apply ((recurrent_countable (co.trans (miss a ha))).preimage inj).mono
  intro x hx
  refine ⟨(hf (mem_range_self x)).1,mem_iInter.mpr fun n => ?_⟩
  obtain ⟨N,hN⟩ := hk x n
  obtain ⟨m,l,hm⟩ := hx N
  exact mem_iUnion₂.mpr ⟨_,(hN m l).1,mem_iUnion.mpr ⟨hm,(hN m l).2⟩⟩

/-- A reduction for a MAD family covers all branches by one countable
set per member. Countably many exceptional fibers take care of paths
whose label range is finite. This does not use regularity of c. -/
theorem continuum_le_of_reduction {A : Set (Set ℕ)} (ha : MAD A)
    (red : Katetov (generatedIdeal A) trace) : 𝔠 ≤ #A := by
  obtain ⟨k,hk⟩ := red
  let E := ⋃ m : ℕ, visits (k ⁻¹' Iic m)
  have smallE : E.Countable := countable_iUnion fun m =>
    trace_small.mp (hk _ (inIdeal_of_finite A (finite_le_nat m)))
  let X := fun a : A => E ∪ visits (k ⁻¹' a.val)
  have small (a : A) : #(X a) ≤ ℵ₀ := le_aleph0_iff_set_countable.mpr
    (smallE.union (trace_small.mp (hk _ (inIdeal_of_mem a.property))))
  have all : Set.univ ⊆ ⋃ a, X a := by
    intro x _
    let y (n) := k (PiNat.res x n)
    by_cases big : (range y).Infinite
    · obtain ⟨a,am,hi⟩ := ha.2 _ big
      refine mem_iUnion.mpr ⟨⟨a,am⟩,Or.inr fun m => ?_⟩
      by_contra! no
      refine hi (((finite_lt_nat m).image y).subset ?_)
      rintro _ ⟨⟨n,rfl⟩,hit⟩
      exact ⟨n,lt_of_not_ge (fun l => no n l hit),rfl⟩
    obtain ⟨M,hM⟩ := (not_infinite.mp big).bddAbove
    obtain ⟨a,am⟩ := ha.1.1.nonempty
    exact mem_iUnion.mpr ⟨⟨a,am⟩,Or.inl (mem_iUnion.mpr
      ⟨M,fun m => ⟨m,le_rfl,hM (mem_range_self m)⟩⟩)⟩
  by_contra! lt
  have l := (mk_le_mk_of_subset all).trans_lt
    (SmallUnions.uniform lt aleph0_lt_continuum.le X aleph0_lt_continuum small)
  simp only [mk_univ,Space,lift_id,mk_arrow,mk_bool,mk_nat,two_power_aleph0,lt_self_iff_false] at l

/-- Chodounský–Guzmán (2021), Proposition 32(1). The local version
prohibits a witness even below a single nonzero Boolean part. -/
theorem of_lt_continuum {A : Set (Set ℕ)} (ha : MAD A) (small : #A < 𝔠)
    {p : Algebra} (inf : p ≤ infiniteValue v)
    (miss : ∀ a ∈ A, p ≤ finiteOn v a) : p = ⊥ := by
  by_contra pos
  exact small.not_ge (continuum_le_of_reduction ha
    (trace_reduction pos inf (fun _ hs => finiteOn_ideal hs miss)))

theorem preserves_small {A : Set (Set ℕ)} (ha : MAD A) (small : #A < 𝔠)
    (hv : InfiniteName v) : (⨅ a : A, finiteOn v a.val) = ⊥ :=
  of_lt_continuum ha small (le_top.trans (infiniteValue_iff.mpr hv).ge)
    (fun a ha => iInf_le _ (⟨a,ha⟩ : A))

end InfinitaryCombinatorics.Forcing.Sacks
