import InfinitaryCombinatorics.Forcing.EDGlue

/-! Induct on a finite root from the top. Outside the root each
coordinate disappears eventually. At the last common coordinate,
replace the finitely many promises by their Boolean cluster names. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

namespace Presentation
variable {I : Type} [LinearOrder I] (C : Presentation I (· ≠ ·))

private theorem late {A : Set I} {s : Finset I} {p : ℕ → Raw I}
    (rare : ∀ j ∈ A, j ∉ s → ∃ k, ∀ n ≥ k, (p n).atCoord j = blank)
    (r : Raw I) (k : ℕ) : ∃ m ≥ k, ∀ n ≥ m, ∀ j ∈ A, j ∉ s →
      r.atCoord j = blank ∨ (p n).atCoord j = blank := by
  classical
  have get (j : I) : ∃ m, ∀ n ≥ m, j ∈ A → j ∉ s → (p n).atCoord j = blank := by
    by_cases h : j ∈ A ∧ j ∉ s
    · obtain ⟨m,hm⟩ := rare _ h.1 h.2
      exact ⟨m,fun n l _ _ => hm n l⟩
    exact ⟨0,fun _ _ a b => (h ⟨a,b⟩).elim⟩
  choose m hm using get
  refine ⟨max k ((support r).sup m),le_max_left _ _,fun n l j hj out => ?_⟩
  by_cases e : r.atCoord j = blank
  · exact Or.inl e
  exact Or.inr (hm j n ((Finset.le_sup (f := m) (mem_support.mpr e)).trans
    ((le_max_right _ _).trans l)) hj out)

theorem accum {A : Set I} (init : IsLowerSet A) (s : Finset I) (sub : ↑s ⊆ A)
    (p : ℕ → Raw I)
    (same : ∀ i ∈ s, ∀ n, ((p n).atCoord i).1 = ((p 0).atCoord i).1 ∧
      ((p n).atCoord i).2.card = ((p 0).atCoord i).2.card)
    (rare : ∀ j ∈ A, j ∉ s → ∃ k, ∀ n ≥ k, (p n).atCoord j = blank) :
    ∃ q, C.Accum A p q := by
  classical
  induction s using Finset.induction_on_max generalizing A with
  | empty =>
    refine ⟨⟨fun _ => blank,by simp⟩,fun r _ k => ?_⟩
    obtain ⟨n,kn,h⟩ := late rare r k
    let f (j) := if r.atCoord j = blank then (p n).atCoord j else r.atCoord j
    have fin : {j | f j ≠ blank}.Finite := by
      apply (r.finite.union (p n).finite).subset
      intro j hj
      by_cases e : r.atCoord j = blank
      · exact Or.inr (by simpa [f,e] using hj)
      exact Or.inl e
    let t : Raw I := ⟨f,fin⟩
    refine ⟨n,kn,t,fun j hj => ?_,fun j hj => ?_⟩
    · by_cases er : r.atCoord j = blank
      · exact C.blank_under j er
      exact C.copy (A := {j}) (p := t) (q := r) (by intro x hx; have ex : x = j := hx; subst x; exact if_neg er) j rfl
    rcases h n le_rfl j hj (by simp) with er | ep
    · exact C.copy (A := {j}) (p := t) (q := p n) (by intro x hx; have ex : x = j := hx; subst x; exact if_pos er) j rfl
    exact C.blank_under j ep
  | insert i s before ih =>
    have ia : i ∈ A := sub (Finset.mem_insert_self _ _)
    have old : Iio i ⊆ A := fun _ h => init (le_of_lt h) ia
    obtain ⟨q,hq⟩ := ih (A := Iio i) (isLowerSet_Iio _) (fun j hj => before j hj)
      (fun j hj => same j (Finset.mem_insert_of_mem hj))
      (fun j hj out => rare j (old hj) (by
        simp only [Finset.mem_insert,not_or]
        exact ⟨ne_of_lt hj,out⟩))
    let b := (p 0).atCoord i
    have same' := same i (Finset.mem_insert_self _ _)
    let req (a : Fin b.2.card) (n : ℕ) :=
      ((p n).atCoord i).2.orderEmbOfFin (same' n).2 a
    obtain ⟨F,hit⟩ := C.capture i hq req
    let z (j) := if j = i then (b.1,F) else q.atCoord j
    have fin : {j | z j ≠ blank}.Finite := (q.finite.insert i).subset fun j h => by
      by_cases e : j = i
      · exact Or.inl e
      exact Or.inr (by simpa [z,e] using h)
    let y : Raw I := ⟨z,fin⟩
    refine ⟨y,fun r ry k => ?_⟩
    have early : Ext C.rule (Iio i) r q := by
      intro j hj
      have l := ry j (old hj)
      have eq : y.atCoord j = q.atCoord j := if_neg (ne_of_lt hj)
      rwa [eq] at l
    let a := r.atCoord i
    have mid : y.atCoord i = (b.1,F) := if_pos rfl
    have main := ry i ia
    rw [mid] at main
    obtain ⟨len,_,digits,rules⟩ := main
    let D := {m : Fin a.1.1 | b.1.1 ≤ m.val}
    let code (m : D) := (m.val.val,digit a m.val.val m.val.isLt)
    let U := Finset.univ.image code
    have tests : ∀ u ∈ U, ∀ j ∈ F, C.rule i r j u.1 u.2 := by
      intro u hu
      obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hu
      exact rules _ m.property m.val.isLt
    obtain ⟨m,km,off⟩ := late rare r k
    obtain ⟨n,mn,t,tr,tp,ok⟩ := hit r early U tests m
    refine ⟨n,km.trans mn,C.glue tr tp (fun j hj l => off n mn j hj ?_) ?_⟩
    · simp only [Finset.mem_insert,not_or]
      exact ⟨l.ne',fun e => l.not_gt (before j e)⟩
    have eqcell : (p n).atCoord i = (b.1,((p n).atCoord i).2) :=
      Prod.ext (same' n).1 rfl
    rw [eqcell]
    refine ⟨len,digits,fun u hu v j hj => ?_⟩
    have mem : j ∈ range (((p n).atCoord i).2.orderEmbOfFin (same' n).2) := by
      rw [Finset.range_orderEmbOfFin]
      exact hj
    obtain ⟨w,rfl⟩ := mem
    let l : D := ⟨⟨u,v⟩,hu⟩
    exact ok (code l) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) w

end Presentation

end InfinitaryCombinatorics.Forcing.StemIteration
