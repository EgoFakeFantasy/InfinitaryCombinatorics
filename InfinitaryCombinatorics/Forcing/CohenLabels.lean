import InfinitaryCombinatorics.Forcing.CohenTrace

/-!
# Binary labellings of a failed countable dense-hit test

The key is to keep *every* refinement reachable from the current row:
wait along true digits for its next scheduled occurrence, then choose
false. One injection works simultaneously for all small sets. We turn
the same labelling into a destruction name for one Cohen real.
-/

namespace InfinitaryCombinatorics.Forcing.Cohen

open Set SetIdeal

variable {J : SetIdeal ℕ}

/-- A labelling by rows, decreasing under extension and locally
surjective onto all the refinements of the current row. -/
theorem schedule_rows {R : Set (Set ℕ)} (ne : R.Nonempty) (hc : R.Countable) :
    ∃ row : List Bool → Set ℕ, (∀ s, row s ∈ R) ∧
      (∀ s t, s <:+ t → row t ⊆ row s) ∧
      ∀ s y, y ∈ R → y ⊆ row s → ∃ t, s <:+ t ∧ row t = y := by
  classical
  obtain ⟨e,he⟩ := hc.exists_eq_range ne
  let next (s : List Bool) := e (Nat.unpair s.length).1
  let row : List Bool → Set ℕ := List.rec (motive := fun _ : List Bool => Set ℕ) (e 0)
    (fun i s r => if i then r else if next s ⊆ r then next s else r)
  have wait (s : List Bool) : row (true :: s) = row s := rfl
  have take (s : List Bool) :
      row (false :: s) = @ite (Set ℕ) (next s ⊆ row s) (Classical.propDecidable _) (next s) (row s) := rfl
  have mono (s : List Bool) (i : Bool) : row (i :: s) ⊆ row s := by
    cases i
    · rw [take]
      split
      · assumption
      exact Subset.rfl
    exact Subset.rfl
  refine ⟨row,?_,?_,?_⟩
  · intro s
    induction s with
    | nil => rw [he]; exact mem_range_self 0
    | cons i s ih =>
      cases i
      · rw [take]
        split
        · rw [he]; exact mem_range_self _
        exact ih
      exact ih
  · rintro s _ ⟨l,rfl⟩
    induction l with
    | nil => exact Subset.rfl
    | cons i l ih => exact (mono (l ++ s) i).trans ih
  · intro s y hy sub
    rw [he] at hy
    obtain ⟨i,rfl⟩ := hy
    let n := Nat.pair i s.length
    let r := n - s.length
    let t := List.replicate r true ++ s
    have same (k : ℕ) : row (List.replicate k true ++ s) = row s := by
      induction k with
      | zero => simp
      | succ k ih => rw [List.replicate_succ,List.cons_append,wait,ih]
    have len : t.length = n := by
      simp only [t,List.length_append,List.length_replicate,r]
      exact Nat.sub_add_cancel (Nat.right_le_pair _ _)
    have idx : next t = e i := by simp only [next,len,n,Nat.unpair_pair]
    refine ⟨false :: t,(List.suffix_append _ _).trans (List.suffix_cons _ _),?_⟩
    rw [take,idx,show row t = row s from same r,if_pos sub]

/-- The finite initial segment of labels is controlled by a single
length bound, uniformly for all branches. -/
theorem fresh_labels (row : List Bool → Set ℕ) (inf : ∀ s, (row s).Infinite) :
    ∃ k : List Bool → ℕ, Function.Injective k ∧ (∀ s, s.length ≤ k s) ∧
      ∀ s, k s ∈ row s := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (List Bool)
  let f := Function.invFun e
  have back (s) : f (e s) = s := Function.leftInverse_invFun he s
  choose pick mem next using fun i n : ℕ => (inf (f i)).exists_gt (max (f i).length n)
  let g : ℕ → ℕ := Nat.rec (pick 0 0) (fun n x => pick (n+1) x)
  have mono : StrictMono g := strictMono_nat_of_lt_succ fun n =>
    (le_max_right _ _).trans_lt (next (n+1) (g n))
  have step (n) : (f n).length ≤ g n ∧ g n ∈ row (f n) := by
    cases n with
    | zero => exact ⟨(le_max_left _ _).trans (next 0 0).le,mem 0 0⟩
    | succ i => exact ⟨(le_max_left _ _).trans (next _ (g i)).le,mem _ (g i)⟩
  exact ⟨g ∘ e,mono.injective.comp he,fun s => by simpa only [back] using! (step (e s)).1,
    fun s => by simpa only [back] using! (step (e s)).2⟩

/-- Failure produces a *single* growing injection witnessing the
Katětov reduction, with domain the entire tree. -/
theorem labels_of_not_denseHit (bad : ¬ DenseHit J) :
    ∃ k : List Bool → ℕ, Function.Injective k ∧ (∀ s, s.length ≤ k s) ∧
      KatetovMap J trace k := by
  unfold DenseHit at bad
  obtain ⟨R,h⟩ := not_forall.mp bad
  obtain ⟨ne,h⟩ := Classical.not_imp.mp h
  obtain ⟨hc,h⟩ := Classical.not_imp.mp h
  obtain ⟨inf,h⟩ := Classical.not_imp.mp h
  obtain ⟨row,mem,mono,onto⟩ := schedule_rows ne hc
  obtain ⟨k,inj,grow,lab⟩ := fresh_labels row (fun s => inf _ (mem s))
  refine ⟨k,inj,grow,fun a ha => trace_avoiding.mpr (fun s => ?_)⟩
  have miss : ∃ y ∈ R, y ⊆ row s ∧ (y ∩ a).Finite := by
    by_contra no
    exact h ⟨a,ha,_,mem s,fun y hy l f => no ⟨y,hy,l,f⟩⟩
  obtain ⟨y,hy,sub,fin⟩ := miss
  obtain ⟨t,st,eq⟩ := onto s y hy sub
  obtain ⟨m,hm⟩ := fin.bddAbove
  let u := List.replicate (m+1) false ++ t
  have le : m < u.length := by simp [u]; omega
  have tu : t <:+ u := List.suffix_append _ _
  refine ⟨u,st.trans tu,fun v uv hv => ?_⟩
  have l : k v ∈ y := eq ▸ mono t v (tu.trans uv) (lab v)
  exact not_lt_of_ge (hm ⟨l,hv⟩) (le.trans_le (uv.length_le.trans (grow v)))

private def digit (n : ℕ) : Bool := decide (n ≠ 0)

private theorem lift_avoiding {W : Set (List Bool)} (h : Avoiding W) :
    ∀ s : List ℕ, ∃ t, s <:+ t ∧ ∀ u, t <:+ u → u.map digit ∉ W := by
  let d (i : Bool) : ℕ := if i then 1 else 0
  have right (i : Bool) : digit (d i) = i := by cases i <;> decide
  intro s
  obtain ⟨t,⟨v,rfl⟩,av⟩ := h (s.map digit)
  refine ⟨v.map d ++ s,List.suffix_append _ _,?_⟩
  rintro _ ⟨u,rfl⟩
  apply av
  rw [List.map_append,List.map_append,List.map_map,show digit ∘ d = id from funext right,List.map_id]
  exact List.suffix_append _ _

theorem destroy_of_labels {k : List Bool → ℕ} (grow : ∀ s, s.length ≤ k s)
    (small : KatetovMap J trace k) :
    ∃ v : ℕ → Completion (Poset ℕ), InfiniteName v ∧
      ∀ a : Set ℕ, J.Small (· ∈ a) → finiteOn v a = ⊤ := by
  let g := fun s : List ℕ => k (s.map digit)
  have length (s : List ℕ) : s.length ≤ g s := by simpa only [List.length_map] using grow (s.map digit)
  exact ⟨MadMiller.transfer g,MadMiller.transfer_infinite length,
    fun a ha => MadMiller.transfer_finite_of_avoids
      (lift_avoiding (trace_avoiding.mp (small a ha)))⟩

end InfinitaryCombinatorics.Forcing.Cohen
