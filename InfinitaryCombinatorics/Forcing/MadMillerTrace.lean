import InfinitaryCombinatorics.Forcing.MadMillerRead
import InfinitaryCombinatorics.Filters.Reductions
import InfinitaryCombinatorics.Invariants.Classical

/-! The Miller trace obstruction. The trace uses *infinitely many*
initial segments, not containment of the entire path. Kσ-smallness
in Baire space is coded by an eventual bound (equivalently, inclusion
in a countable union of pointwise bounded boxes). -/
namespace InfinitaryCombinatorics.Forcing.MadMiller

open Set Invariants SetIdeal Cardinal

/-- First n coordinates in reverse chronological order. -/
def path (x : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => x n :: path x n

theorem path_length (x : ℕ → ℕ) (n : ℕ) : (path x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem path_mono (x : ℕ → ℕ) {m n : ℕ} (l : m ≤ n) : path x m <:+ path x n := by
  induction n, l using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ n _ ih => exact ih.trans (List.suffix_cons _ _)

def Often (W : Set (List ℕ)) (x : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ n ≥ m, path x n ∈ W

def trace : SetIdeal (List ℕ) where
  Small W := ∃ b, ∀ x, Often {w | W w} x → EventuallyLE x b
  empty_small := by
    refine ⟨fun _ => 0,fun x hx => ?_⟩
    obtain ⟨_,_,hh⟩ := hx 0
    exact False.elim hh
  subset_small := by
    rintro W U ⟨b,hb⟩ h
    refine ⟨b,fun x hx => hb x fun m => ?_⟩
    obtain ⟨n,l,hn⟩ := hx m
    exact ⟨n,l,h _ hn⟩
  union_small := by
    rintro W U ⟨b,hb⟩ ⟨c,hc⟩
    refine ⟨fun n => max (b n) (c n),fun x hx => ?_⟩
    by_cases h : Often {w | W w} x
    · obtain ⟨N,hN⟩ := hb x h
      exact ⟨N,fun n l => (hN n l).trans (le_max_left _ _)⟩
    unfold Often at h
    push Not at h
    obtain ⟨M,hM⟩ := h
    have hu : Often {w | U w} x := by
      intro m
      obtain ⟨n,l,hn⟩ := hx (max m M)
      exact ⟨n,(le_max_left _ _).trans l,Or.resolve_left hn (hM n ((le_max_right _ _).trans l))⟩
    obtain ⟨N,hN⟩ := hc x hu
    exact ⟨N,fun n l => (hN n l).trans (le_max_right _ _)⟩

theorem trace_small {W : Set (List ℕ)} :
    trace.Small (· ∈ W) ↔ ∃ b, ∀ x, Often W x → EventuallyLE x b := Iff.rfl

/-- Brendle–Yatabe, Definition 2.1.3(2): the same initial-segment
test, using a countable cover by pointwise bounded boxes. -/
theorem trace_small_iff_boxes (W : Set (List ℕ)) :
    trace.Small (· ∈ W) ↔ ∃ C : Set (ℕ → ℕ), C.Countable ∧
      ∀ x, Often W x → ∃ b ∈ C, x ≤ b := by
  constructor
  · rintro ⟨b,hb⟩
    let g (p : ℕ × ℕ) (n : ℕ) := if n < p.1 then p.2 else b n
    refine ⟨range g,countable_range _,fun x hx => ?_⟩
    obtain ⟨N,hN⟩ := hb x hx
    obtain ⟨M,hM⟩ := ((finite_lt_nat N).image x).bddAbove
    refine ⟨g (N,M),mem_range_self _,fun n => ?_⟩
    by_cases l : n < N
    · simpa [g,l] using hM (mem_image_of_mem x l)
    simpa [g,l] using hN n (le_of_not_gt l)
  rintro ⟨C,hC,box⟩
  obtain ⟨b,hb⟩ := countable_functions_bounded hC
  refine ⟨b,fun x hx => ?_⟩
  obtain ⟨g,hg,l⟩ := box x hx
  exact EventuallyLE.trans ⟨0,fun i _ => l i⟩ (hb _ hg)

theorem trace_admissible : Admissible trace := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨n,hn⟩ := hb (fun n => b n + 1) (fun m => ⟨m,le_rfl,trivial⟩)
    exact Nat.not_succ_le_self _ (hn n le_rfl)
  intro s
  refine ⟨fun _ => 0,fun x hx => ?_⟩
  obtain ⟨n,l,e⟩ := hx (s.length+1)
  have eq := congrArg List.length (show path x n = s from e)
  rw [path_length] at eq
  exact False.elim (by omega)

variable {W : Set (List ℕ)} {s t : List ℕ}

/-- The paths visiting W infinitely often are unbounded above this address. -/
private def Large (W : Set (List ℕ)) (s : List ℕ) : Prop :=
  ∀ b, ∃ x, Often W x ∧ path x s.length = s ∧ ¬ EventuallyLE x b

private theorem earlier {x : ℕ → ℕ} (l : s <:+ t) (e : path x t.length = t) :
    path x s.length = s := by
  have h := path_mono x l.length_le
  rw [e] at h
  rcases List.suffix_or_suffix_of_suffix h l with r | r
  · exact r.eq_of_length (path_length _ _)
  exact (r.eq_of_length (path_length _ _).symm).symm

private theorem Large.down (h : Large W t) (l : s <:+ t) : Large W s := by
  intro b
  obtain ⟨x,hx,e,r⟩ := h b
  exact ⟨x,hx,earlier l e,r⟩

/-- A single bound disposes of every small cone. -/
private theorem prune (W : Set (List ℕ)) :
    ∃ b, ∀ x, Often W x → ¬ EventuallyLE x b → ∀ n, Large W (path x n) := by
  classical
  have ex (s : List ℕ) :
      ∃ b, ¬ Large W s → ∀ x, Often W x → path x s.length = s → EventuallyLE x b := by
    by_cases h : Large W s
    · exact ⟨fun _ => 0,fun e => False.elim (e h)⟩
    have h' := h
    unfold Large at h'
    push Not at h'
    exact ⟨h'.choose,fun _ => h'.choose_spec⟩
  choose f hf using ex
  obtain ⟨b,hb⟩ := countable_functions_bounded (countable_range f)
  refine ⟨b,fun x hx ne n => ?_⟩
  by_contra sm
  exact ne ((hf _ sm x hx (by rw [path_length])).trans (hb _ (mem_range_self _)))

private theorem Large.mark (h : Large W s) :
    ∃ t, s <:+ t ∧ t ∈ W ∧ Large W t := by
  obtain ⟨b,hb⟩ := prune W
  obtain ⟨x,hx,e,ne⟩ := h b
  obtain ⟨n,l,hn⟩ := hx s.length
  exact ⟨path x n,e ▸ path_mono x l,hn,hb x hx ne n⟩

private theorem Large.split (h : Large W s) :
    ∃ t, s <:+ t ∧ {i | Large W (i :: t)}.Infinite := by
  classical
  by_contra! fin
  let row (m : ℕ) := {t : List ℕ | s <:+ t ∧ Large W t ∧ t.length = s.length + m}
  have small (m : ℕ) : (row m).Finite := by
    induction m with
    | zero =>
      refine (finite_singleton s).subset ?_
      rintro t ⟨l,_,e⟩
      exact (l.eq_of_length e.symm).symm
    | succ m ih =>
      refine (ih.biUnion fun t ht => (fin t ht.1).image (fun i => i :: t)).subset ?_
      rintro (_ | ⟨i,u⟩) ⟨l,big,e⟩
      · simp at e
      have len : u.length = s.length + m := Nat.succ.inj e
      have su : s <:+ u := by
        rcases List.suffix_or_suffix_of_suffix l (List.suffix_cons i u) with r | r
        · exact r
        have eq := r.eq_of_length (le_antisymm r.length_le (by omega))
        exact eq ▸ List.suffix_refl _
      exact mem_iUnion₂.mpr ⟨u,⟨su,big.down (List.suffix_cons _ _),len⟩,i,big,rfl⟩
  have bounded (m : ℕ) :=
    ((small m).biUnion fun t ht => fin t ht.1).bddAbove
  choose g hg using bounded
  obtain ⟨b,hb⟩ := prune W
  obtain ⟨x,hx,e,ne⟩ := h (fun n => max (b n) (g (n - s.length)))
  have large : ∀ n, Large W (path x n) := by
    apply hb x hx
    rintro ⟨N,hN⟩
    exact ne ⟨N,fun n l => (hN n l).trans (le_max_left _ _)⟩
  apply ne
  refine ⟨s.length,fun n l => le_max_of_le_right ?_⟩
  apply hg
  have st : s <:+ path x n := by
    have u := path_mono x l
    rwa [e] at u
  exact mem_iUnion₂.mpr ⟨path x n,⟨st,large n,(path_length _ _).trans (Nat.add_sub_of_le l).symm⟩,
    large (n+1)⟩

/-- A trace-positive set of hits yields an actual marked splitting
skeleton. This argument uses neither CH nor a forcing absoluteness principle. -/
theorem marked_of_positive (h : Positive trace W) :
    ∃ g : List ℕ → List ℕ, Separated g ∧
      ∀ s, ∃ t, t <:+ g s ∧ s.length ≤ t.length ∧ t ∈ W := by
  classical
  have root : Large W [] := by
    intro b
    by_contra! no
    exact h ⟨b,fun x hx => no _ hx rfl⟩
  let S := {t : List ℕ // Large W t}
  have step (t : S) : ∃ u : List ℕ, (∃ v, t.val <:+ v ∧ v ∈ W ∧ v <:+ u) ∧
      {i | Large W (i :: u)}.Infinite := by
    obtain ⟨v,tv,hv,bv⟩ := t.property.mark
    obtain ⟨u,vu,hi⟩ := bv.split
    exact ⟨u,⟨v,tv,hv,vu⟩,hi⟩
  choose node mark split using step
  let dir (t : S) := (split t).natEmbedding _
  let run : List ℕ → S := List.rec (motive := fun _ => S) ⟨[],root⟩
    (fun i _ t => ⟨(dir t i).val :: node t,(dir t i).property⟩)
  have ext (t : S) : t.val <:+ node t := by
    obtain ⟨v,l,_,r⟩ := mark t
    exact l.trans r
  have grow (s : List ℕ) : s.length ≤ (run s).val.length := by
    induction s with
    | nil => exact Nat.zero_le _
    | cons i s ih => exact Nat.succ_le_succ (ih.trans (ext _).length_le)
  refine ⟨node ∘ run, ?_, fun s => ?_⟩
  · intro s
    exact ⟨fun i => (dir (run s) i).val,Subtype.val_injective.comp (dir _).injective,
      fun i => ext (run (i :: s))⟩
  obtain ⟨v,l,hw,r⟩ := mark (run s)
  exact ⟨v,r,(grow s).trans l.length_le,hw⟩

theorem Sparse.trace_small_preimage {k : List ℕ → ℕ} {a : Set ℕ} (h : Sparse k a) :
    trace.Small (· ∈ (k ⁻¹' a : Set (List ℕ))) := by
  by_contra h'
  obtain ⟨g,hg,marks⟩ := marked_of_positive h'
  exact h g hg marks

theorem trace_reduction {J : SetIdeal ℕ} {b : Algebra} {v : ℕ → Algebra}
    (pos : b ≠ ⊥) (inf : b ≤ infiniteValue v) (miss : ∀ a : Set ℕ, J.Small (· ∈ a) → b ≤ finiteOn v a) :
    Katetov J trace := by
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ pos
  obtain ⟨R⟩ := reading (l.trans inf)
  exact ⟨R.label,fun a ha => (R.sparse (l.trans (miss a ha))).trace_small_preimage⟩

/-- The size obstruction for *any* Katětov witness. It need not be
injective, or even have infinite range on every branch: first exclude
the bounded ranges with countably many small initial intervals. -/
theorem dominating_le_of_reduction {A : Set (Set ℕ)} (ha : MAD A)
    (h : Katetov (generatedIdeal A) trace) : dominatingNumber ≤ #A := by
  classical
  obtain ⟨k,hk⟩ := h
  have trunc (n : ℕ) : ∃ b, ∀ x, Often (k ⁻¹' Iio n) x → EventuallyLE x b :=
    trace_small.mp (hk _ (inIdeal_of_finite A (finite_lt_nat n)))
  choose B hB using trunc
  obtain ⟨b,hb⟩ := countable_functions_bounded (countable_range B)
  have each (a : A) : ∃ g, ∀ x, Often (k ⁻¹' a.val) x → EventuallyLE x g :=
    trace_small.mp (hk _ (inIdeal_of_mem a.property))
  choose G hG using each
  let F (a : A) (n : ℕ) := max (b n) (G a n)
  have dom : Dominating (range F) := by
    intro x
    let y (n : ℕ) := k (path x n)
    by_cases big : (range y).Infinite
    · obtain ⟨a,am,hi⟩ := ha.2 _ big
      let u : A := ⟨a,am⟩
      have hx : Often (k ⁻¹' a) x := by
        intro m
        by_contra! no
        refine hi (((finite_lt_nat m).image y).subset ?_)
        rintro _ ⟨⟨n,rfl⟩,hit⟩
        exact ⟨n,lt_of_not_ge (fun l => no n l hit),rfl⟩
      obtain ⟨N,hN⟩ := hG u x hx
      exact ⟨F u,mem_range_self _,N,fun n l => (hN n l).trans (le_max_right _ _)⟩
    obtain ⟨M,hM⟩ := (not_infinite.mp big).bddAbove
    have hx : Often (k ⁻¹' Iio (M+1)) x :=
      fun m => ⟨m,le_rfl,Nat.lt_succ_of_le (hM (mem_range_self m))⟩
    obtain ⟨N,hN⟩ := (hB _ _ hx).trans (hb _ (mem_range_self _))
    obtain ⟨a,am⟩ := ha.1.1.nonempty
    exact ⟨F ⟨a,am⟩,mem_range_self _,N,fun n l => (hN n l).trans (le_max_left _ _)⟩
  exact (minimumSize_le dom).trans mk_range_le

/-- Chodounský–Guzmán, Proposition 32(2), in the original local form:
no nonzero Boolean part destroys a MAD family smaller than d. -/
theorem of_lt_d {A : Set (Set ℕ)} (ha : MAD A) (small : #A < dominatingNumber)
    {b : Algebra} {v : ℕ → Algebra} (inf : b ≤ infiniteValue v)
    (miss : ∀ a ∈ A, b ≤ finiteOn v a) : b = ⊥ := by
  by_contra pos
  exact small.not_ge (dominating_le_of_reduction ha
    (trace_reduction pos inf (fun _ hs => finiteOn_ideal hs miss)))

theorem preserves_small {A : Set (Set ℕ)} (ha : MAD A) (small : #A < dominatingNumber)
    {v : ℕ → Algebra} (hv : InfiniteName v) : (⨅ a : A, finiteOn v a.val) = ⊥ :=
  of_lt_d ha small (le_top.trans (infiniteValue_iff.mpr hv).ge)
    (fun a ha => iInf_le _ (⟨a,ha⟩ : A))

end InfinitaryCombinatorics.Forcing.MadMiller
