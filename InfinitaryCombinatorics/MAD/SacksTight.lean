import InfinitaryCombinatorics.MAD.SacksCells
import InfinitaryCombinatorics.MAD.Tight
import InfinitaryCombinatorics.Forcing.MadNames

/-! Tight ideals and tight MAD families survive a single Sacks algebra.
We obtain one old witness on a perfect strengthening, not necessarily
on the entire initial Boolean condition. -/
namespace InfinitaryCombinatorics.Forcing.Sacks
open Set Invariants MADTheory Cardinal

/-- Relative dense families of basic cells can all be realized by one
perfect condition. The second fusion stays in the countable family of
cells at each finite stage: arbitrary perfect refinements need not have
interior in the original condition. -/
theorem Cell.realize {q : Poset} (d : ℕ → Algebra)
    (hit : ∀ n, ∀ u : Cell q, ∃ w : Cell q, w.cond ≤ u.cond ∧ cone w.cond ≤ d n) :
    ∃ r ≤ q, ∀ n, cone r ≤ d n := by
  obtain ⟨u⟩ := Cell.inhabited q
  choose g le win using hit
  choose split sub apart using Cell.fork (q := q)
  let T : List Bool → Cell q :=
    List.rec (motive := fun _ => Cell q) u (fun b l r => split (g l.length r) b)
  let D (l : List Bool) := (T l).cond.val
  have step (l : List Bool) (b : Bool) : D (b :: l) ⊆ (g l.length (T l)).cond.val :=
    sub _ b
  have dis : CantorScheme.Disjoint D := by
    rintro l (_|_) (_|_) ne
    · exact (ne rfl).elim
    · exact apart _
    · exact (apart _).symm
    exact (ne rfl).elim
  have dom (x : Space) : x ∈ (CantorScheme.inducedMap D).1 := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => D (PiNat.res x n)) (fun n => ?_) (fun n => (T _).cond.property.2)
      (T (PiNat.res x 0)).cond.property.1.closed.isCompact
      (fun n => (T (PiNat.res x n)).cond.property.1.closed)
    exact (step (PiNat.res x n) (x n)).trans (le _ _)
  let f (x : Space) := (CantorScheme.inducedMap D).2 ⟨x,dom x⟩
  have inj : Function.Injective f := fun _ _ e =>
    congrArg Subtype.val (dis.map_injective e)
  let V (n : ℕ) (s : List.Vector Bool n) := (g n (T s.val)).cond
  let U (n : ℕ) := ⋃ s, (V n s).val
  let C := q.val ∩ ⋂ n, U n
  have closed : IsClosed C := q.property.1.closed.inter (isClosed_iInter fun n =>
    isClosed_iUnion_of_finite fun s => (V n s).property.1.closed)
  have inc : range f ⊆ C := by
    rintro _ ⟨x,rfl⟩
    have branch (n : ℕ) : f x ∈ D (PiNat.res x n) :=
      CantorScheme.map_mem (A := D) ⟨x,dom x⟩ n
    refine ⟨u.sub (branch 0),mem_iInter.mpr fun n => mem_iUnion.mpr
      ⟨⟨PiNat.res x n,PiNat.res_length x n⟩,?_⟩⟩
    have mem := step (PiNat.res x n) (x n) (branch (n+1))
    rw [PiNat.res_length] at mem
    exact mem
  obtain ⟨K,h,nk,l⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable closed (large inc inj)
  let r : Poset := ⟨K,h,nk⟩
  exact ⟨r,fun _ hx => (l hx).1,fun n =>
    (cover (p := r) (v := V n) fun _ hx => mem_iInter.mp (l hx).2 n).trans
      (iSup_le fun s => win _ _)⟩

/-- In the Sacks extension, a countable list of positive names can
simultaneously be hit infinitely by one ground ideal member. -/
theorem hits_below {I : SetIdeal ℕ}
    (tight : ∀ s : ℕ → Set ℕ, (∀ i, SetIdeal.Positive I (s i)) →
      ∃ b : Set ℕ, I.Small (· ∈ b) ∧ ∀ i, (s i ∩ b).Infinite)
    (v : ℕ → ℕ → Algebra) {p : Algebra} (pos : p ≠ ⊥)
    (hv : ∀ j, ∀ s : Set ℕ, I.Small (· ∈ s) → p ≤ meetValue (v j) sᶜ) :
    ∃ r : Poset, cone r ≤ p ∧ ∃ b : Set ℕ, I.Small (· ∈ b) ∧ ∀ j, cone r ≤ meetValue (v j) b := by
  obtain ⟨_,⟨P,rfl⟩,lp⟩ := cone_dense.2 _ pos
  obtain ⟨q,hq,read⟩ := cell_reading P (fun n => v (Nat.unpair n).1 (Nat.unpair n).2)
  have co : cone q ≤ p := (cone_mono hq).trans lp
  let Y (a : ℕ × Cell q) := possiblePoints (v a.1) (cone a.2.cond)
  have yes (a : ℕ × Cell q) : SetIdeal.Positive I (Y a) := by
    intro small
    have l := (cone_mono a.2.sub).trans co
    obtain ⟨n,h⟩ := compatible_piece (cone_pos a.2.cond)
      ((l.trans (hv a.1 _ small)).trans (iInf_le _ 0))
    rw [inf_iSup_eq] at h
    obtain ⟨_,hit⟩ := positive_join h
    have mem : n ∈ Y a :=
      fun e => hit (bot_unique ((inf_le_inf_left _ inf_le_left).trans_eq e))
    exact hit (by simp [checkSubset,mem])
  letI : Nonempty (Cell q) := Cell.inhabited q
  obtain ⟨S,hS⟩ := (countable_range Y).exists_eq_range (range_nonempty _)
  have posS (i) : SetIdeal.Positive I (S i) := by
    obtain ⟨a,e⟩ := show S i ∈ range Y from hS.symm ▸ mem_range_self i
    exact e ▸ yes a
  obtain ⟨b,hb,hits⟩ := tight S posS
  let d (n : ℕ) := ⨆ m ≥ (Nat.unpair n).2,
    (v (Nat.unpair n).1 ⊓ checkSubset Algebra b) m
  have hit (n) (u : Cell q) : ∃ w : Cell q, w.cond ≤ u.cond ∧ cone w.cond ≤ d n := by
    let j := (Nat.unpair n).1
    have mem := mem_range_self (f := Y) (j,u)
    rw [hS] at mem
    obtain ⟨i,hi⟩ := mem
    have hh := hits i
    rw [hi] at hh
    obtain ⟨m,⟨hm,inb⟩,km⟩ := infinite_tail_point hh (Nat.unpair n).2
    have test := read u (Nat.pair j m)
    simp only [Nat.unpair_pair] at test
    obtain ⟨w,sub,win⟩ := test hm
    exact ⟨w,sub,le_iSup_of_le m (le_iSup_of_le km (le_inf win (by simp [checkSubset,inb])))⟩
  obtain ⟨r,l,win⟩ := Cell.realize d hit
  exact ⟨r,(cone_mono l).trans co,b,hb,fun j => le_iInf fun n => by
    simpa only [d,Nat.unpair_pair] using win (Nat.pair j n)⟩

/-- The Boolean truth value for preserving tightness. The old witness
is inside the join, so it can vary between incompatible conditions. -/
theorem hits_value {I : SetIdeal ℕ}
    (tight : ∀ s : ℕ → Set ℕ, (∀ i, SetIdeal.Positive I (s i)) →
      ∃ b : Set ℕ, I.Small (· ∈ b) ∧ ∀ i, (s i ∩ b).Infinite)
    (v : ℕ → ℕ → Algebra) {p : Algebra}
    (hv : ∀ j, ∀ s : Set ℕ, I.Small (· ∈ s) → p ≤ meetValue (v j) sᶜ) :
    p ≤ ⨆ b : Set ℕ, ⨆ _ : I.Small (· ∈ b), ⨅ j, meetValue (v j) b := by
  let z := ⨆ b : Set ℕ, ⨆ _ : I.Small (· ∈ b), ⨅ j, meetValue (v j) b
  refine (le_compl_iff_disjoint_right.mpr
    (disjoint_iff.mpr (show p ⊓ zᶜ = ⊥ from ?_))).trans_eq (compl_compl _)
  by_contra ne
  obtain ⟨r,l,b,hb,hit⟩ := hits_below tight v ne
    (fun j s hs => inf_le_left.trans (hv j s hs))
  have yes : cone r ≤ z := le_iSup_of_le b (le_iSup_of_le hb (le_iInf hit))
  exact cone_pos r (bot_unique ((le_inf yes (l.trans inf_le_right)).trans inf_compl_eq_bot.le))

/-- In particular a positive condition cannot add an infinite set
orthogonal to every member of the old ideal. -/
theorem no_orthogonal {I : SetIdeal ℕ}
    (tight : ∀ s : ℕ → Set ℕ, (∀ i, SetIdeal.Positive I (s i)) →
      ∃ b : Set ℕ, I.Small (· ∈ b) ∧ ∀ i, (s i ∩ b).Infinite)
    {v : ℕ → Algebra} {p : Algebra} (hv : p ≤ infiniteValue v)
    (ho : ∀ b : Set ℕ, I.Small (· ∈ b) → p ≤ finiteOn v b) : p = ⊥ := by
  by_contra hp
  have pos (b : Set ℕ) (hb : I.Small (· ∈ b)) : p ≤ meetValue v bᶜ := by
    have miss := ho b hb
    rw [finiteOn_eq] at miss
    have e : meetValue v b ⊔ meetValue v bᶜ = infiniteValue v := by
      rw [← meetValue_union,union_compl_self]
      have all : checkSubset Algebra Set.univ = ⊤ := by funext n; simp [checkSubset]
      rw [meetValue,all,inf_top_eq]
    exact (le_inf miss (hv.trans_eq e.symm)).trans
      (by rw [inf_sup_left,compl_inf_eq_bot,bot_sup_eq]; exact inf_le_right)
  obtain ⟨r,l,b,hb,hh⟩ := hits_below tight (fun _ => v) hp (fun _ => pos)
  have bound := (l.trans (ho b hb)).trans_eq (finiteOn_eq v b)
  exact cone_pos r (bot_unique ((le_inf (hh 0) bound).trans inf_compl_eq_bot.le))

variable {A : Set (Set ℕ)}

/-- A single perfect strengthening and one ground ideal element
simultaneously meet all rows infinitely. -/
theorem preserves_tight (h : Tight A) (v : ℕ → ℕ → Algebra) {p : Algebra} (hp : p ≠ ⊥)
    (hv : ∀ j, PositiveBelow A p (v j)) :
    ∃ r : Poset, cone r ≤ p ∧ ∃ b, InIdeal A b ∧ ∀ j, cone r ≤ meetValue (v j) b :=
  hits_below (I := generatedIdeal A) h.2 v hp hv

theorem mad_below (h : Tight A) {v : ℕ → Algebra} {p : Algebra} (hv : p ≤ infiniteValue v)
    (ho : ∀ a ∈ A, p ≤ finiteOn v a) : p = ⊥ :=
  no_orthogonal (I := generatedIdeal A) h.2 hv (fun _ hb => finiteOn_ideal hb ho)

theorem preserves_mad (h : Tight A) {v : ℕ → Algebra} (hv : InfiniteName v) :
    (⨅ a : A, finiteOn v a.val) = ⊥ :=
  mad_below h (le_top.trans_eq (infiniteValue_iff.mpr hv).symm)
    (fun a ha => iInf_le _ (⟨a,ha⟩ : A))

/-- With a small tight family the actual upper and lower clauses of
MADValue both hold. The lower clause covers arbitrary new AD names. -/
theorem mad_of_tight (h : Tight A) (size : #A ≤ ℵ₁) : MADValue Algebra ℵ₁ := by
  refine ⟨⟨A,fun a => checkSubset _ a.val,infinite_coe_iff.mpr h.1.1,size,
    ground_ad h.1.2,fun v hv => ?_⟩,fun _ => countable_ad_escape⟩
  simpa only [finiteOn_eq,meetValue] using preserves_mad h hv

theorem mad (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : MADValue Algebra ℵ₁ := by
  obtain ⟨lo,ba,hi⟩ := almostDisjointness_bounds
  obtain ⟨A,h,_,_,size⟩ := tight_of_b_eq_c (le_antisymm (ba.trans hi) (ch.le.trans lo))
  exact mad_of_tight h (size.trans ch).le

end InfinitaryCombinatorics.Forcing.Sacks
