import InfinitaryCombinatorics.MAD.SacksTrace
import InfinitaryCombinatorics.Filters.Blass
import InfinitaryCombinatorics.Filters.Points

/-! The restricted-domain and one-to-one forms of the Sacks test in
Brendle–Yatabe (2005), Theorem 2.4.5(ii)–(v). The proof uses perfect
subsets of the *limsup* of the cylinders. -/
namespace InfinitaryCombinatorics.Forcing.Sacks

open Set SetIdeal

variable {W : Set (List Bool)} {J : SetIdeal ℕ}

theorem visits_measurable (W : Set (List Bool)) : MeasurableSet (visits W) := by
  let U (n : ℕ) := {x : Space | PiNat.res x n ∈ W}
  have op (n) : IsOpen (U n) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => Filter.mem_of_superset
      ((PiNat.isOpen_cylinder _ x n).mem_nhds (PiNat.self_mem_cylinder x n)) ?_
    intro y hy
    rw [PiNat.cylinder_eq_res] at hy
    change PiNat.res y n ∈ W
    rw [show PiNat.res y n = PiNat.res x n from hy]
    exact hx
  have eq : visits W = ⋂ m, ⋃ n ≥ m, U n := by
    ext x
    simp only [visits,U,mem_setOf,mem_iInter,mem_iUnion]
    simp
  rw [eq]
  exact MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => (op n).measurableSet

/-- A genuine perfect set of branches visiting W, not merely points in
the closure of the cylinders of W. -/
theorem visits_perfect (pos : Positive trace W) :
    ∃ q : Poset, q.val ⊆ visits W := by
  obtain ⟨f,l,c,i⟩ := perfect_injection (visits_measurable W) pos
  obtain ⟨K,h,nk,s⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
    (isCompact_range c).isClosed (large (Subset.refl _) i)
  exact ⟨⟨K,h,nk⟩,s.trans l⟩

private theorem fresh_cell {q : Poset} (sub : q.val ⊆ visits W) (f : W → ℕ)
    (small : ∀ m : ℕ, trace.Small (· ∈ (Subtype.val '' (f ⁻¹' Iic m : Set W))))
    (u : Cell q) (n m : ℕ) :
    ∃ t : W × Cell q, m < f t.1 ∧ n ≤ t.1.val.length ∧ t.2.cond ≤ u.cond ∧
      t.2.cond.val ⊆ patch t.1.val := by
  let bad := Subtype.val '' (f ⁻¹' Iic m : Set W)
  obtain ⟨x,hx,out⟩ := not_subset.mp
    (show ¬u.cond.val ⊆ visits bad from fun h =>
      uncountable u.cond ((trace_small.mp (small m)).mono h))
  change ¬ ∀ k : ℕ, ∃ l ≥ k, PiNat.res x l ∈ bad at out
  push Not at out
  obtain ⟨k,hk⟩ := out
  obtain ⟨l,le,hit⟩ := sub (u.sub hx) (max n k)
  let w : W := ⟨PiNat.res x l,hit⟩
  have more : m < f w := by
    by_contra! h
    exact hk l ((le_max_right _ _).trans le) ⟨w,h,rfl⟩
  obtain ⟨v,_,hv⟩ := Cell.inside (q := q) hx.2 (u.clopen.2.inter
    (PiNat.isOpen_cylinder _ x l)) ⟨hx.1,PiNat.self_mem_cylinder _ _⟩
  refine ⟨(w,v),more,?_,fun _ h => ⟨(hv h).1,h.2⟩,?_⟩
  · exact ((le_max_left _ _).trans le).trans_eq (PiNat.res_length _ _).symm
  intro y hy
  have h := (hv hy).2
  rw [PiNat.cylinder_eq_res] at h
  change PiNat.res y (PiNat.res x l).length = PiNat.res x l
  rwa [PiNat.res_length]

/-- A single thinning works for all small preimages: it strictly
separates the labels and embeds the branch space in the limsup. -/
theorem thin_trace (pos : Positive trace W) (f : W → ℕ)
    (small : ∀ m : ℕ, trace.Small (· ∈ (Subtype.val '' (f ⁻¹' Iic m : Set W)))) :
    ∃ t : List Bool → W, Function.Injective (f ∘ t) ∧ ∀ U : Set W,
      trace.Small (· ∈ Subtype.val '' U) → trace.Small (· ∈ t ⁻¹' U) := by
  classical
  obtain ⟨q,sub⟩ := visits_perfect pos
  obtain ⟨root⟩ := Cell.inhabited q
  choose split below apart using Cell.fork (q := q)
  let T := W × Cell q
  obtain ⟨init,_⟩ := fresh_cell sub f small root 0 0
  let rank : List Bool → ℕ := Encodable.encode
  have inj : Function.Injective rank := Encodable.encode_injective
  have up (s : List Bool) (i : Bool) : rank s < rank (i :: s) := by
    unfold rank
    rw [Encodable.encode_list_cons]
    exact Nat.lt_succ_of_le (Nat.right_le_pair _ _)
  let start (p : List Bool → T) : List Bool → Cell q
    | [] => root
    | i :: s => split (p s).2 i
  have pick (s : List Bool) (p : List Bool → T) :
      ∃ t : T, (∀ u, rank u < rank s → f (p u).1 < f t.1) ∧
        s.length ≤ t.1.val.length ∧ t.2.cond ≤ (start p s).cond ∧
        t.2.cond.val ⊆ patch t.1.val := by
    have fin := (finite_lt_nat (rank s)).preimage inj.injOn
    obtain ⟨m,hm⟩ := (fin.image (fun u => f (p u).1)).bddAbove
    obtain ⟨t,h,l⟩ := fresh_cell sub f small (start p s) s.length m
    exact ⟨t,fun u hu => lt_of_le_of_lt (hm (mem_image_of_mem _ hu)) h,l⟩
  choose node grow lab under mem using pick
  let P := Nat.rec (motive := fun _ => List Bool → T) (fun _ => init)
    (fun n p s => if rank s = n then node s p else p s)
  let e (s) := P (rank s + 1) s
  have stable (s : List Bool) (n : ℕ) (hn : rank s < n) : P n s = e s := by
    change rank s + 1 ≤ n at hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n l ih =>
      change (if rank s = n then node s (P n) else P n s) = e s
      rw [if_neg (Nat.ne_of_lt l),ih]
  have stage (s) : e s = node s (P (rank s)) := if_pos rfl
  have strict (s t) (l : rank s < rank t) : f (e s).1 < f (e t).1 := by
    rw [stage t,← stable s _ l]
    exact grow t _ s l
  refine ⟨fun s => (e s).1,fun s t h => ?_,fun U hu => ?_⟩
  · rcases lt_trichotomy (rank s) (rank t) with l | l | l
    · exact False.elim ((strict s t l).ne h)
    · exact inj l
    exact False.elim ((strict t s l).ne h.symm)
  let D (s) := (e s).2.cond.val
  have step (s) (i : Bool) :
      D (i :: s) ⊆ (split (e s).2 i).cond.val := by
    unfold D
    rw [stage (i :: s),← stable s _ (up s i)]
    exact under (i :: s) (P (rank (i :: s)))
  have dis : CantorScheme.Disjoint D := by
    rintro l (_|_) (_|_) ne
    · exact (ne rfl).elim
    · exact (apart _).mono (step l false) (step l true)
    · exact (apart _).symm.mono (step l true) (step l false)
    exact (ne rfl).elim
  have dom (x : Space) : x ∈ (CantorScheme.inducedMap D).1 := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => D (PiNat.res x n)) (fun n => ?_) (fun n => (e _).2.cond.property.2)
      (e (PiNat.res x 0)).2.cond.property.1.closed.isCompact
      (fun n => (e _).2.cond.property.1.closed)
    exact (step (PiNat.res x n) (x n)).trans (below _ _)
  let g (x : Space) := (CantorScheme.inducedMap D).2 ⟨x,dom x⟩
  have gi : Function.Injective g := fun _ _ h =>
    congrArg Subtype.val (dis.map_injective h)
  apply trace_small.mpr
  apply ((trace_small.mp hu).preimage gi).mono
  intro x hx m
  obtain ⟨n,ge,hit⟩ := hx m
  let s := PiNat.res x n
  have branch : g x ∈ (e s).2.cond.val :=
    CantorScheme.map_mem (A := D) ⟨x,dom x⟩ n
  have ok : g x ∈ patch (e s).1.val := by
    rw [stage s] at branch ⊢
    exact mem s _ branch
  have grow' : s.length ≤ (e s).1.val.length := by
    rw [stage s]
    exact lab s _
  exact ⟨_,ge.trans ((PiNat.res_length x n).ge.trans grow'),(e s).1,hit,
    (show PiNat.res (g x) (e s).1.val.length = (e s).1.val from ok).symm⟩

/-- The positive domain is a true subtype. A reduction on just one
positive domain suffices to recover a globally injective reduction. -/
theorem injective_of_domain (hj : Admissible J) (pos : Positive trace W)
    (f : W → ℕ) (hf : ∀ a : Set ℕ, J.Small (· ∈ a) →
      trace.Small (· ∈ (Subtype.val '' (f ⁻¹' a : Set W)))) :
    ∃ g : List Bool → ℕ, Function.Injective g ∧
      ∀ a : Set ℕ, J.Small (· ∈ a) → trace.Small (· ∈ g ⁻¹' a) := by
  obtain ⟨t,hi,ht⟩ := thin_trace pos f (fun m => hf _ (hj.finite_small (finite_le_nat m)))
  exact ⟨f ∘ t,hi,fun a ha => ht _ (hf a ha)⟩

theorem trace_iff_domain (hj : Admissible J) (hW : Positive trace W) :
    Katetov J trace ↔ ∃ f : W → ℕ, ∀ a : Set ℕ, J.Small (· ∈ a) →
      trace.Small (· ∈ (Subtype.val '' (f ⁻¹' a : Set W))) := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun w => f w.val,fun a ha => trace.subset_small (hf a ha) ?_⟩
    rintro _ ⟨w,h,rfl⟩
    exact h
  rintro ⟨f,hf⟩
  obtain ⟨g,_,hg⟩ := injective_of_domain hj hW f hf
  exact ⟨g,hg⟩

theorem trace_iff_injective (hj : Admissible J) :
    Katetov J trace ↔ ∃ f : List Bool → ℕ, Function.Injective f ∧
      ∀ a : Set ℕ, J.Small (· ∈ a) → trace.Small (· ∈ f ⁻¹' a) := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := (trace_iff_domain (W := univ) hj trace_admissible.1).mp h
    exact injective_of_domain (W := univ) hj trace_admissible.1 f hf
  exact fun ⟨f,_,hf⟩ => ⟨f,hf⟩

theorem trace_iff_katetovBlass (hj : Admissible J) :
    Katetov J trace ↔ KatetovBlass J trace := by
  refine ⟨fun h => ?_,fun h => h.katetov⟩
  obtain ⟨f,inj,hf⟩ := (trace_iff_injective hj).mp h
  exact ⟨f,fun _ h => h.preimage inj.injOn,hf⟩

theorem trace_iff_injective_domain (hj : Admissible J) (hW : Positive trace W) :
    Katetov J trace ↔ ∃ f : W → ℕ, Function.Injective f ∧
      ∀ a : Set ℕ, J.Small (· ∈ a) → trace.Small (· ∈ (Subtype.val '' (f ⁻¹' a : Set W))) := by
  constructor
  · intro h
    obtain ⟨f,inj,hf⟩ := (trace_iff_injective hj).mp h
    refine ⟨f ∘ Subtype.val,inj.comp Subtype.val_injective,
      fun a ha => trace.subset_small (hf a ha) ?_⟩
    rintro _ ⟨w,l,rfl⟩
    exact l
  exact fun ⟨f,_,hf⟩ => (trace_iff_domain hj hW).mpr ⟨f,hf⟩

/-- The original universal quantifiers: every positive subdomain,
every labeling on that subdomain, and a positive set of hits. -/
theorem no_trace_iff_positive (hj : Admissible J) :
    ¬ Katetov J trace ↔ ∀ W : Set (List Bool), Positive trace W → ∀ f : W → ℕ,
      ∃ a : Set ℕ, J.Small (· ∈ a) ∧ Positive trace (Subtype.val '' (f ⁻¹' a : Set W)) := by
  constructor
  · intro h W hW f
    by_contra! miss
    exact h ((trace_iff_domain hj hW).mpr ⟨f,fun a ha => of_not_not (miss a ha)⟩)
  intro h red
  obtain ⟨f,hf⟩ := (trace_iff_domain (J := J) (W := univ) hj trace_admissible.1).mp red
  obtain ⟨a,ha,pos⟩ := h univ trace_admissible.1 f
  exact pos (hf a ha)

theorem no_trace_iff_positive_injective (hj : Admissible J) :
    ¬ Katetov J trace ↔ ∀ W : Set (List Bool), Positive trace W → ∀ f : W → ℕ,
      Function.Injective f →
      ∃ a : Set ℕ, J.Small (· ∈ a) ∧ Positive trace (Subtype.val '' (f ⁻¹' a : Set W)) := by
  refine ⟨fun h W hW f _ => (no_trace_iff_positive hj).mp h W hW f, ?_⟩
  intro h red
  obtain ⟨f,hi,hf⟩ := (trace_iff_injective_domain (W := univ) hj trace_admissible.1).mp red
  obtain ⟨a,ha,pos⟩ := h univ trace_admissible.1 f hi
  exact pos (hf a ha)

theorem no_trace_iff_injective (hj : Admissible J) :
    ¬ Katetov J trace ↔ ∀ f : List Bool → ℕ, Function.Injective f →
      ∃ a : Set ℕ, J.Small (· ∈ a) ∧ Positive trace (f ⁻¹' a) := by
  constructor
  · intro h f _
    by_contra! miss
    exact h ⟨f,fun a ha => of_not_not (miss a ha)⟩
  intro h red
  obtain ⟨f,hi,hf⟩ := (trace_iff_injective hj).mp red
  obtain ⟨a,ha,pos⟩ := h f hi
  exact pos (hf a ha)

end InfinitaryCombinatorics.Forcing.Sacks
