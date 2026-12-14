import InfinitaryCombinatorics.Forcing.StemStages

/-! The coordinate real. Extend a stem by one digit after refining
the earlier condition to decide finitely many promised values. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

namespace Presentation
variable {I : Type} [LinearOrder I] {R : ℕ → ℕ → Prop} (C : Presentation I R)

def len (i : I) (p : C.Poset) := ((raw p).atCoord i).1.1
def read (i : I) (p : C.Poset) (n : ℕ) (h : n < C.len i p) :=
  digit ((raw p).atCoord i) n h

noncomputable def real (i : I) := PrefixNames.generic (D := fun _ => ℕ) (C.len i) (C.read i)

theorem ext {p q : C.Poset} : p ≤ q ↔ Ext C.rule univ (raw p) (raw q) := by
  change C.finalOrder.le (raw p) (raw q) ↔ _
  rw [C.final_eq]

theorem stable (i : I) : PrefixNames.EndExtends (D := fun _ => ℕ) (C.len i) (C.read i) := by
  intro p q l
  have e := C.ext.mp l i (mem_univ i)
  exact ⟨e.1,e.2.2.1⟩

/-- Alter one coordinate, leaving the earlier part fixed. -/
theorem changeAt_fixed (i : I) (p : C.Poset) (a : Cell I)
    (ok : let b := (raw p).atCoord i
          b.1.1 ≤ a.1.1 ∧ b.2 ⊆ a.2 ∧
          (∀ n (h : n < b.1.1) (k : n < a.1.1), digit a n k = digit b n h) ∧
          ∀ n, b.1.1 ≤ n → ∀ k : n < a.1.1, ∀ j ∈ b.2, C.rule i (raw p) j n (digit a n k)) :
    ∃ q ≤ p, (raw q).atCoord i = a ∧
      ∀ j, j ≠ i → (raw q).atCoord j = (raw p).atCoord j := by
  classical
  let f (j) := if j = i then a else (raw p).atCoord j
  have fin : {j | f j ≠ blank}.Finite :=
    ((raw p).finite.insert i).subset fun j h => by
      by_cases e : j = i
      · exact Or.inl e
      exact Or.inr (by simpa [f,e] using h)
  let q := cond C.finalOrder ⟨f,fin⟩
  have same (j) (ne : j ≠ i) : (raw q).atCoord j = (raw p).atCoord j := if_neg ne
  have eq : (raw q).atCoord i = a := if_pos rfl
  refine ⟨q,C.ext.mpr ?_,eq,same⟩
  intro j _
  by_cases ne : j = i
  · subst j
    simp only [eq]
    obtain ⟨l,m,s,d⟩ := ok
    exact ⟨l,m,s,fun n h k t u =>
      C.mono (C.copy fun r lt => same r (ne_of_lt lt)) (d n h k t u)⟩
  simp only [same j ne]
  exact ⟨le_rfl,Finset.Subset.refl _,fun _ _ _ => trivial,fun _ l k => (k.not_ge l).elim⟩

theorem changeAt (i : I) (p : C.Poset) (a : Cell I)
    (ok : let b := (raw p).atCoord i
          b.1.1 ≤ a.1.1 ∧ b.2 ⊆ a.2 ∧
          (∀ n (h : n < b.1.1) (k : n < a.1.1), digit a n k = digit b n h) ∧
          ∀ n, b.1.1 ≤ n → ∀ k : n < a.1.1, ∀ j ∈ b.2, C.rule i (raw p) j n (digit a n k)) :
    ∃ q ≤ p, (raw q).atCoord i = a := by
  obtain ⟨q,l,h,_⟩ := C.changeAt_fixed i p a ok
  exact ⟨q,l,h⟩

theorem promise (i : I) (p : C.Poset) (j : I) :
    ∃ q ≤ p, j ∈ ((raw q).atCoord i).2 := by
  classical
  let b := (raw p).atCoord i
  obtain ⟨q,l,e⟩ := C.changeAt i p (b.1,insert j b.2)
    ⟨le_rfl,Finset.subset_insert _ _,fun _ _ _ => rfl,fun _ l k => (k.not_ge l).elim⟩
  exact ⟨q,l,by rw [e]; exact Finset.mem_insert_self _ _⟩

theorem allowance (large : Stem.AllowsLarge R) (i : I) (p : C.Poset) (n : ℕ) (s : Finset I) :
    ∃ q : C.Part i, q ≤ cond (C.earlier i) (raw p) ∧
      ∃ m : ℕ, ∀ a > m, ∀ j ∈ s, C.rule i (raw q) j n a := by
  classical
  obtain ⟨e,_,spec⟩ := C.interp i
  induction s using Finset.induction_on with
  | empty => exact ⟨_,le_rfl,0,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨q,l,m,h⟩ := ih
    have total : cone q ≤ ⨆ b, (e j).val n b := le_top.trans ((e j).property.1 n).ge
    obtain ⟨r,rq,b,rb⟩ := cone_le_iSup_iff.mp total q le_rfl
    refine ⟨r,rq.trans l,max m b,fun a ha k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | old
    · exact (spec _ _ _ _).mpr (rb.trans (le_iSup_of_le b
        (le_iSup_of_le (large _ _ ((le_max_right _ _).trans_lt ha)) le_rfl)))
    have u : (C.earlier i).le (raw r) (raw q) := rq
    rw [C.earlier_eq] at u
    exact C.mono u (h a ((le_max_left _ _).trans_lt ha) k old)

/-- Prepare all earlier decisions once. Changing the chosen digit
then leaves every other coordinate unchanged. -/
theorem append_fixed (large : Stem.AllowsLarge R) (i : I) (p : C.Poset) :
    ∃ r : C.Poset, ∃ m : ℕ, ∀ a > m, ∃ q ≤ p, C.len i q = C.len i p + 1 ∧
      cone q ≤ C.real i (C.len i p) a ∧
      ∀ j, j ≠ i → (raw q).atCoord j = (raw r).atCoord j := by
  let n := C.len i p
  obtain ⟨w,l,m,h⟩ := C.allowance large i p n ((raw p).atCoord i).2
  obtain ⟨r,rp,rw,eq⟩ := C.graft C.final_eq i p w l
  have sub : (C.earlier i).le (raw r) (raw w) := rw
  rw [C.earlier_eq] at sub
  refine ⟨r,m,fun a ha => ?_⟩
  let b := (raw p).atCoord i
  let d : Cell I := (⟨n+1,fun j => if u : j.val < n then digit b j.val u else a⟩,b.2)
  have ok : let c := (raw r).atCoord i
            c.1.1 ≤ d.1.1 ∧ c.2 ⊆ d.2 ∧
            (∀ k (u : k < c.1.1) (v : k < d.1.1), digit d k v = digit c k u) ∧
            ∀ k, c.1.1 ≤ k → ∀ v : k < d.1.1, ∀ j ∈ c.2, C.rule i (raw r) j k (digit d k v) := by
    rw [eq]
    refine ⟨Nat.le_succ _,Finset.Subset.refl _,fun _ u _ => dif_pos u,?_⟩
    intro k u v j hj
    have e : k = n := le_antisymm (Nat.le_of_lt_succ v) u
    subst k
    have hit : digit d n v = a := dif_neg (lt_irrefl n)
    rw [hit]
    exact C.mono sub (h a ha j hj)
  obtain ⟨q,qr,qeq,same⟩ := C.changeAt_fixed i r d ok
  have length : C.len i q = n+1 := congrArg (fun c : Cell I => c.1.1) qeq
  have lt : n < C.len i q := length.symm ▸ Nat.lt_succ_self n
  have val : C.read i q n lt = a := by
    have aux (c : Cell I) (eqc : c = d) (h : n < c.1.1) : digit c n h = a := by
      subst c
      exact dif_neg (lt_irrefl n)
    exact aux _ qeq lt
  exact ⟨q,qr.trans rp,length,(PrefixNames.decides (D := fun _ => ℕ)
    (C.len i) (C.read i) lt).trans_eq (congrArg (C.real i n) val),same⟩

theorem append (large : Stem.AllowsLarge R) (i : I) (p : C.Poset) :
    ∃ m : ℕ, ∀ a > m, ∃ q ≤ p, C.len i q = C.len i p + 1 ∧
      cone q ≤ C.real i (C.len i p) a := by
  obtain ⟨_,m,h⟩ := C.append_fixed large i p
  refine ⟨m,fun a ha => ?_⟩
  obtain ⟨q,l,len,hit,_⟩ := h a ha
  exact ⟨q,l,len,hit⟩

theorem extend (large : Stem.AllowsLarge R) (i : I) (p : C.Poset) (n : ℕ) :
    ∃ q ≤ p, n ≤ C.len i q := by
  induction n with
  | zero => exact ⟨p,le_rfl,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨r,rp,u⟩ := ih
    obtain ⟨m,h⟩ := C.append large i r
    obtain ⟨q,qr,l,_⟩ := h _ (Nat.lt_succ_self m)
    exact ⟨q,qr.trans rp,(Nat.succ_le_succ u).trans_eq l.symm⟩

theorem partition (large : Stem.AllowsLarge R) (i : I) : PartitionName (C.real i) :=
  PrefixNames.partition _ _ (C.stable i) (fun p n => C.extend large i p (n+1))

end Presentation

end InfinitaryCombinatorics.Forcing.StemIteration
