import InfinitaryCombinatorics.PCF.TimedRefinement

/-!
# Countable tables over fixed domains

The upper bound for all the columns along a descent is computed from
the starting cells of that input. Only the fixed lower bound σ and the
ambient regular cardinal ν enter the choice of tables.
-/

namespace InfinitaryCombinatorics.PCF.Timed
open Set Cardinal
universe u
variable {Y X K : Type u} {σ ν κ : Cardinal.{u}}

/-- The last thinning leaves uncountably many indices, so that a
single countable label set can still be selected afterwards. -/
private structure RichRows (R : Set (Set Y)) : Prop where
  cof : RowCofinal R
  down : ∀ v ∈ R, ∀ w ⊆ v, w ∈ R
  thin : ∀ S : Set Y, ¬ S.Countable →
    ∃ U ⊆ S, ¬ U.Countable ∧ ∀ v ⊆ U, v.Countable → v ∈ R

private theorem initial_rows (size : #Y ≤ ℵ₁) : RichRows {v : Set Y | v.Countable} := by
  refine ⟨?_,fun _ hv _ sub => Set.Countable.mono sub hv,
    fun S many => ⟨S,Subset.rfl,many,fun _ _ cnt => cnt⟩⟩
  simpa using small_countable_rows (s := (univ : Set Y)) (by rw [mk_univ]; exact size)

private theorem RichRows.add {R : Set (Set Y)} (old : RichRows R)
    (h : QuietThrough κ) (size : #Y ≤ ℵ₁) {r : Y → Cardinal.{u}}
    (reg : ∀ i, (r i).IsRegular) (large : ∀ i, ℵ₁ < r i) (bound : ∀ i, r i ≤ κ) :
    RichRows (R ∩ GoodRows r κ) := by
  have down : ∀ v ∈ GoodRows r κ, ∀ w ⊆ v, w ∈ GoodRows r κ :=
    fun _ hv _ sub => ⟨hv.1.mono sub,fun τ hw => hv.2 τ (hw.mono sub)⟩
  refine ⟨old.cof.inter (h.good_rows size reg large) old.down down,
    fun v hv w sub => ⟨old.down v hv.1 w sub,down v hv.2 w sub⟩,?_⟩
  intro S many
  obtain ⟨U,inc,unc,prev⟩ := old.thin S many
  obtain ⟨T,sub,ht,ok⟩ := h.single_column_on (r := r) U unc reg large bound
  exact ⟨T,sub.trans inc,ht,fun v hv cnt => ⟨prev v (hv.trans sub) cnt,cnt,
    fun τ w => ok τ ⟨v,hv,cnt.le_aleph0,w⟩⟩⟩

private theorem short_tables (reg : ν.IsRegular) (high : ℵ₁ < ν)
    (L : ℕ → Set (Set (Set X))) (width : ∀ n, ShortLayer ν (L n)) :
    ∃ F : Set (Set X), #F < ν ∧ (∀ d ∈ F, #d = ℵ₀) ∧
      ∀ n, ∀ Q ∈ L n, ∀ d : Set X, #d = ℵ₀ →
        (∀ x ∈ d, ∃ Z ∈ Q, #Z ≤ ℵ₁ ∧ x ∈ Z) → ∃ t ∈ F, d ⊆ t := by
  let A := ⋃ R : range L, R.val
  have cnt := (countable_range L).le_aleph0.trans_lt (aleph0_lt_aleph_one.trans high)
  have few : #A < ν := by
    apply (card_iUnion_lt_iff_forall_of_isRegular reg cnt).mpr
    rintro ⟨_,n,rfl⟩
    exact (width n).1
  have sub (n : ℕ) : L n ⊆ A :=
    subset_iUnion (fun R : range L => R.val) ⟨_,mem_range_self n⟩
  obtain ⟨F,num,card,hit⟩ := tables_of_layers (le_max_left ℵ₁ #A) L
    (fun n => (mk_le_mk_of_subset (sub n)).trans (le_max_right _ _)) (fun n => (width n).2)
  exact ⟨F,num.trans_lt (max_lt high few),card,hit⟩

/-- At each index k, the tables only depend on the root at k. An input
may select a different k for each label set. Every hit comes from one
of those very indices, even if the assignment is not injective. -/
theorem tables_for_roots (h : QuietThrough ν) (reg : ν.IsRegular)
    (hs : ℵ₁ ≤ σ) (lt : Order.succ σ < ν)
    {T : Set (Set (Point σ))} (num : #T ≤ σ) (count : ∀ t ∈ T, #t ≤ ℵ₀)
    (pick : ∀ (Y : Type u) (l : Y → Finset (Point σ)) (S : Set Y), ¬ S.Countable →
      ∃ t : T, ∃ v ⊆ S, v.Countable ∧ v.Infinite ∧ ∀ i ∈ v, (l i : Set (Point σ)) ⊆ t.val)
    (root : K → Set (Set X)) (size : ∀ k, #(root k) ≤ ℵ₁) :
    ∃ F : K → Set (Set X), (∀ k, #(F k) < ν) ∧ (∀ k, ∀ d ∈ F k, #d = ℵ₀) ∧
      ∀ (Y : Type u) (x : Y → X), #Y = ℵ₁ → Function.Injective x →
      ∀ e : Y → Set X, (∀ i, x i ∈ e i) → (∀ i, #(e i) < ν) →
      ∀ (l : Y → Finset (Point σ)) (ξ : T → K),
      (∀ t : T, ∀ i, (l i : Set (Point σ)) ⊆ t.val → e i ∈ root (ξ t)) →
        ∃ t : T, ∃ d ∈ F (ξ t), #(d ∩ range x : Set X) = ℵ₀ := by
  classical
  have low := (Order.lt_succ σ).trans lt
  have high := hs.trans_lt low
  obtain ⟨a,hr,big,bound,f,shrink,cover⟩ := labelled_descent (X := X) hs
  obtain ⟨nxt,preserve,step⟩ := refine_labels h reg hs low num count hr big (f := f) shrink cover
  let L (k : K) : ℕ → Set (Set (Set X)) := Nat.rec {root k} (fun _ prev => nxt prev)
  have width (k : K) (n : ℕ) : ShortLayer ν (L k n) := by
    induction n with
    | zero =>
      change ShortLayer ν {root k}
      refine ⟨?_,?_⟩
      · rw [mk_singleton]
        exact one_lt_aleph0.trans (aleph0_lt_aleph_one.trans high)
      intro Q hQ
      rw [mem_singleton_iff] at hQ
      rw [hQ]
      exact size k
    | succ n ih => exact preserve _ ih
  choose F short card complete using fun k => short_tables reg high (L k) (width k)
  refine ⟨F,short,card,?_⟩
  intro Y x len inj e hit small l ξ start
  let κ := max (Order.succ σ) (⨆ i, #(e i))
  have cut : κ < ν :=
    max_lt lt (iSup_lt_of_lt_cof_ord ((len.trans_lt high).trans_eq reg.cof_ord.symm) small)
  let State := (Y → Set X) × (Y → Finset (Point σ)) × Set (Set Y)
  let M (n : ℕ) (t : T) := L (ξ t) n
  let valid (n : ℕ) (p : State) : Prop :=
    (∀ i, x i ∈ p.1 i ∧ p.1 i ⊆ e i) ∧ RichRows p.2.2 ∧
      Captures T (M n) p.1 p.2.1 p.2.2
  have advance (n : ℕ) (p : State) : ∃ q : State, valid n p →
      valid (n+1) q ∧ ∀ i, ℵ₁ < #(p.1 i) → #(q.1 i) < #(p.1 i) := by
    by_cases ok : valid n p
    · obtain ⟨d,m,below,held⟩ := step Y (M n) (fun t => width (ξ t) n) κ cut x len.le p.1
        (fun i => (ok.1 i).1) p.2.1 p.2.2 ok.2.1.cof ok.2.1.down ok.2.2
      have bd (i) : a (p.1 i) ≤ κ :=
        (bound _).trans (max_le_max le_rfl ((mk_le_mk_of_subset (ok.1 i).2).trans
          (le_ciSup (f := fun i => #(e i)) Cardinal.bddAbove_of_small i)))
      have rich := ok.2.1.add (h.mono cut.le) len.le (r := a ∘ p.1)
        (fun i => hr _) (fun i => hs.trans_lt (big _)) bd
      exact ⟨(d,m,p.2.2 ∩ GoodRows (a ∘ p.1) κ),fun _ =>
        ⟨⟨fun i => ⟨(below i).1,(below i).2.1.trans (ok.1 i).2⟩,rich,held⟩,
          fun i => (below i).2.2⟩⟩
    exact ⟨p,fun bad => (ok bad).elim⟩
  choose runStep spec using advance
  let run : ℕ → State := Nat.rec ((e,l,{v : Set Y | v.Countable}) : State) runStep
  have good (n : ℕ) : valid n (run n) := by
    induction n with
    | zero =>
      refine ⟨fun i => ⟨hit i,Subset.rfl⟩,initial_rows len.le,?_⟩
      intro t v _ labels
      exact ⟨root (ξ t),mem_singleton _,image_subset_iff.mpr fun i hi => start t i (labels i hi)⟩
    | succ n ih => exact (spec n _ ih).1
  have many : ¬ (univ : Set Y).Countable := by
    intro cnt
    exact aleph0_lt_aleph_one.not_ge (len.symm.trans_le ((mk_univ).ge.trans cnt.le_aleph0))
  obtain ⟨n,wide⟩ := uncountable_small_stage many (fun n => (run n).1)
    (fun n => (spec n _ (good n)).2)
  obtain ⟨U,smallCells,unc,rows⟩ := (good n).2.1.thin _ wide
  obtain ⟨t,v,sub,cnt,inf,labels⟩ := pick Y (run n).2.1 U unc
  obtain ⟨Q,inL,inc⟩ := (good n).2.2 t v (rows v sub cnt) labels
  have cardv : #(x '' v) = ℵ₀ := le_antisymm (cnt.image x).le_aleph0
    (aleph0_le_mk_iff.mpr (inf.image inj.injOn).to_subtype)
  have located : ∀ z ∈ x '' v, ∃ Z ∈ Q, #Z ≤ ℵ₁ ∧ z ∈ Z := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨(run n).1 i,inc (mem_image_of_mem _ hi),smallCells (sub hi),((good n).1 i).1⟩
  obtain ⟨d,hd,includes⟩ := complete (ξ t) n Q inL _ cardv located
  exact ⟨t,d,hd,le_antisymm ((mk_le_mk_of_subset inter_subset_left).trans_eq (card _ d hd))
    (cardv.ge.trans (mk_le_mk_of_subset (subset_inter includes (image_subset_range _ _))))⟩

end InfinitaryCombinatorics.PCF.Timed
