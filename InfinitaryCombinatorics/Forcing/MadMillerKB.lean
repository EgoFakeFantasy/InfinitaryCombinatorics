import InfinitaryCombinatorics.Forcing.MadMillerTrace
import InfinitaryCombinatorics.Filters.Blass
import InfinitaryCombinatorics.Filters.Points

/-! Positive subdomains and injective witnesses for the Miller trace.
Brendle–Yatabe (2005), Theorem 2.4.6(ii)–(v), stated dually in terms of
reductions. All the arguments in this file are on ground-model trees. -/
namespace InfinitaryCombinatorics.Forcing.MadMiller

open Set SetIdeal

variable {W : Set (List ℕ)} {J : SetIdeal ℕ}

private theorem same_suffix {s t u : List ℕ} (ls : s <:+ u) (lt : t <:+ u)
    (e : s.length = t.length) : s = t := by
  rcases List.suffix_or_suffix_of_suffix ls lt with l | l
  · exact l.eq_of_length e
  exact (l.eq_of_length e.symm).symm

/-- Read the union of nested words, including every intermediate address. -/
private theorem read_words {v : ℕ → List ℕ} (l : ∀ n, v n <:+ v (n+1))
    (grow : ∀ n, n ≤ (v n).length) :
    ∃ x, ∀ n s, s <:+ v n → path x s.length = s := by
  have chain {m n : ℕ} (h : m ≤ n) : v m <:+ v n := by
    induction n, h using Nat.le_induction with
    | base => exact List.suffix_refl _
    | succ n _ ih => exact ih.trans (l n)
  have digit (n : ℕ) : ∃ i t, i :: t <:+ v (n+1) ∧ t.length = n := by
    let w := v (n+1)
    let u := w.drop (w.length - (n+1))
    have hu : u.length = n+1 := by
      unfold u
      rw [List.length_drop]
      exact Nat.sub_sub_self (grow _)
    have ne : u ≠ [] := by intro e; simp [e] at hu
    obtain ⟨i,t,e⟩ := List.exists_cons_of_ne_nil ne
    exact ⟨i,t,e ▸ (show u <:+ w from List.drop_suffix _ _),by simpa [e] using hu⟩
  choose x t hx ht using digit
  have initial (m : ℕ) : ∀ n ≥ m, path x m <:+ v n := by
    induction m with
    | zero => exact fun _ _ => List.nil_suffix
    | succ m ih =>
      intro n hn
      have eq := same_suffix (ih (m+1) (Nat.le_succ _))
        ((List.suffix_cons _ _).trans (hx m)) ((path_length _ _).trans (ht m).symm)
      rw [path,eq]
      exact (hx m).trans (chain hn)
  exact ⟨x,fun n s hs => same_suffix (initial _ (max n s.length) (le_max_right _ _))
    (hs.trans (chain (le_max_left _ _))) (path_length _ _)⟩

/-- Converse of `marked_of_positive`. Above any displayed address one can
choose a successor digit beating a prescribed bound at that splitting level. -/
theorem positive_of_marked {g : List ℕ → List ℕ} (hg : Separated g)
    (hm : ∀ s, ∃ t, t <:+ g s ∧ s.length ≤ t.length ∧ t ∈ W) :
    Positive trace W := by
  rintro ⟨b,hb⟩
  have step (s : List ℕ) : ∃ i j, b (g s).length < j ∧ j :: g s <:+ g (i :: s) := by
    obtain ⟨d,hd,e⟩ := hg s
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := (infinite_range_of_injective hd).exists_gt (b (g s).length)
    exact ⟨i,d i,hi,e i⟩
  choose i j hj ht using step
  let w := Nat.rec (motive := fun _ => List ℕ) [] (fun _ s => i s :: s)
  have len (n : ℕ) : (w n).length = n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  have grow (n : ℕ) : n ≤ (g (w n)).length := by
    obtain ⟨t,l,h,_⟩ := hm (w n)
    exact (len n).ge.trans (h.trans l.length_le)
  obtain ⟨x,hx⟩ := read_words (v := fun n => g (w n))
    (fun n => (List.suffix_cons _ _).trans (ht (w n))) grow
  have frequent : Often W x := by
    intro m
    obtain ⟨t,l,h,ht'⟩ := hm (w m)
    exact ⟨t.length,(len m).ge.trans h,(hx m _ l).symm ▸ ht'⟩
  obtain ⟨N,hN⟩ := hb x frequent
  have eq := hx (N+1) _ (ht (w N))
  rw [List.length_cons,path] at eq
  exact (hj (w N)).not_ge ((List.cons.inj eq).1 ▸ hN _ (grow N))

/-- Reading growing marks along a separated tree preserves trace-smallness.
The marks need not themselves form a tree or be selected injectively. -/
theorem trace_pull {g t : List ℕ → List ℕ} (hg : Separated g)
    (ht : ∀ s, t s <:+ g s) (len : ∀ s, s.length ≤ (t s).length)
    (sm : trace.Small (· ∈ W)) : trace.Small (· ∈ t ⁻¹' W) := by
  by_contra pos
  obtain ⟨f,hf,hm⟩ := marked_of_positive pos
  refine positive_of_marked (hg.comp hf) (W := W) (fun s => ?_) sm
  obtain ⟨u,l,h,hu⟩ := hm s
  exact ⟨t u,(ht u).trans (hg.mono l),h.trans (len u),hu⟩

/-- Passing to any positive domain does not weaken this Katětov test.
The functions on the right really have domain W, not all strings. -/
theorem trace_iff_domain (hW : Positive trace W) :
    Katetov J trace ↔ ∃ f : W → ℕ, ∀ a : Set ℕ, J.Small (· ∈ a) →
      trace.Small (· ∈ (Subtype.val '' (f ⁻¹' a : Set W))) := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun w => f w.val,fun a ha => trace.subset_small (hf a ha) ?_⟩
    rintro _ ⟨w,h,rfl⟩
    exact h
  rintro ⟨f,hf⟩
  obtain ⟨g,hg,mark⟩ := marked_of_positive hW
  choose t ht len mem using mark
  refine ⟨fun s => f ⟨t s,mem s⟩,fun a ha =>
    trace.subset_small (trace_pull hg ht len (hf a ha)) ?_⟩
  exact fun s h => ⟨⟨t s,mem s⟩,h,rfl⟩

private theorem large_extension {k : List ℕ → ℕ} (hj : Admissible J)
    (hk : ∀ a : Set ℕ, J.Small (· ∈ a) → trace.Small (· ∈ k ⁻¹' a)) (s : List ℕ) (n : ℕ) :
    ∃ t, s <:+ t ∧ n < k t := by
  by_contra! h
  have sep : Separated (fun u => u ++ s) :=
    fun u => ⟨id,Function.injective_id,fun i => List.suffix_refl _⟩
  apply positive_of_marked sep _ (hk _ (hj.finite_small (finite_le_nat n)))
  intro u
  exact ⟨u ++ s,List.suffix_refl _,by simp,h _ (List.suffix_append _ _)⟩

private def stem (p : List ℕ → List ℕ) : List ℕ → List ℕ
  | [] => []
  | i :: s => i :: p s

/-- Thin the *domain* of any trace reduction through a splitting
embedding. Assign an address only after its parent and use a larger
label than all previously chosen labels. -/
theorem thin_injective {k : List ℕ → ℕ} (hj : Admissible J)
    (hk : ∀ a : Set ℕ, J.Small (· ∈ a) → trace.Small (· ∈ k ⁻¹' a)) :
    ∃ e, Separated e ∧ Function.Injective (k ∘ e) := by
  classical
  let rank : List ℕ → ℕ := Encodable.encode
  have inj : Function.Injective rank := Encodable.encode_injective
  have up (s : List ℕ) (i : ℕ) : rank s < rank (i :: s) := by
    unfold rank
    rw [Encodable.encode_list_cons]
    exact Nat.lt_succ_of_le (Nat.right_le_pair _ _)
  have pick (s : List ℕ) (p : List ℕ → List ℕ) : ∃ t, stem p s <:+ t ∧
      ∀ u, rank u < rank s → k (p u) < k t := by
    have small := (finite_lt_nat (rank s)).preimage inj.injOn
    obtain ⟨m,hm⟩ := (small.image (k ∘ p)).bddAbove
    obtain ⟨t,ls,lt⟩ := large_extension hj hk (stem p s) m
    exact ⟨t,ls,fun u hu => lt_of_le_of_lt (hm (mem_image_of_mem _ hu)) lt⟩
  choose node ext bigger using pick
  let P := Nat.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun n p s => if rank s = n then node s p else p s)
  let e (s) := P (rank s + 1) s
  have stable (s : List ℕ) (n : ℕ) (hn : rank s < n) : P n s = e s := by
    change rank s + 1 ≤ n at hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n l ih =>
      change (if rank s = n then node s (P n) else P n s) = e s
      rw [if_neg (Nat.ne_of_lt l),ih]
  have stage (s) : e s = node s (P (rank s)) := if_pos rfl
  have strict (s t) (l : rank s < rank t) : k (e s) < k (e t) := by
    rw [stage t,← stable s _ l]
    exact bigger t _ s l
  refine ⟨e,fun s => ⟨id,Function.injective_id,fun i => ?_⟩,fun s t h => ?_⟩
  · rw [stage (i :: s),← stable s _ (up s i)]
    exact ext (i :: s) (P (rank (i :: s)))
  rcases lt_trichotomy (rank s) (rank t) with l | l | l
  · exact False.elim ((strict s t l).ne h)
  · exact inj l
  exact False.elim ((strict t s l).ne h.symm)

theorem trace_iff_injective (hj : Admissible J) :
    Katetov J trace ↔ ∃ f : List ℕ → ℕ, Function.Injective f ∧
      ∀ a : Set ℕ, J.Small (· ∈ a) → trace.Small (· ∈ f ⁻¹' a) := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨e,he,inj⟩ := thin_injective hj hk
    have grow (s : List ℕ) : s.length ≤ (e s).length := by
      induction s with
      | nil => exact Nat.zero_le _
      | cons i s ih =>
        obtain ⟨d,_,l⟩ := he s
        exact (Nat.succ_le_succ ih).trans (l i).length_le
    exact ⟨k ∘ e,inj,fun a ha => trace_pull he (fun _ => List.suffix_refl _) grow (hk a ha)⟩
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
  exact fun ⟨f,_,hf⟩ => (trace_iff_domain hW).mpr ⟨f,hf⟩

/-- The original universal quantifiers: every positive subdomain,
every labeling on that subdomain, and a positive set of hits. -/
theorem no_trace_iff_positive :
    ¬ Katetov J trace ↔ ∀ W : Set (List ℕ), Positive trace W → ∀ f : W → ℕ,
      ∃ a : Set ℕ, J.Small (· ∈ a) ∧ Positive trace (Subtype.val '' (f ⁻¹' a : Set W)) := by
  constructor
  · intro h W hW f
    by_contra! miss
    exact h ((trace_iff_domain hW).mpr ⟨f,fun a ha => of_not_not (miss a ha)⟩)
  intro h red
  obtain ⟨f,hf⟩ := (trace_iff_domain (W := univ) (J := J) trace_admissible.1).mp red
  obtain ⟨a,ha,pos⟩ := h univ trace_admissible.1 f
  exact pos (hf a ha)

theorem no_trace_iff_positive_injective (hj : Admissible J) :
    ¬ Katetov J trace ↔ ∀ W : Set (List ℕ), Positive trace W → ∀ f : W → ℕ,
      Function.Injective f →
      ∃ a : Set ℕ, J.Small (· ∈ a) ∧ Positive trace (Subtype.val '' (f ⁻¹' a : Set W)) := by
  refine ⟨fun h W hW f _ => no_trace_iff_positive.mp h W hW f, ?_⟩
  intro h red
  obtain ⟨f,hi,hf⟩ := (trace_iff_injective_domain (W := univ) hj trace_admissible.1).mp red
  obtain ⟨a,ha,pos⟩ := h univ trace_admissible.1 f hi
  exact pos (hf a ha)

theorem no_trace_iff_injective (hj : Admissible J) :
    ¬ Katetov J trace ↔ ∀ f : List ℕ → ℕ, Function.Injective f →
      ∃ a : Set ℕ, J.Small (· ∈ a) ∧ Positive trace (f ⁻¹' a) := by
  constructor
  · intro h f _
    by_contra! miss
    exact h ⟨f,fun a ha => of_not_not (miss a ha)⟩
  intro h red
  obtain ⟨f,hi,hf⟩ := (trace_iff_injective hj).mp red
  obtain ⟨a,ha,pos⟩ := h f hi
  exact pos (hf a ha)

end InfinitaryCombinatorics.Forcing.MadMiller
