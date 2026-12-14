import InfinitaryCombinatorics.Forcing.StemRecursion

/-! Forgetting a tail lifts strengthenings by splicing, even though
the later requirements are names over the preceding order. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

variable {I : Type} [LinearOrder I] {R : ℕ → ℕ → Prop}

/-- Data for the concrete finite support order. No preservation or
chain condition hypothesis is part of this presentation. -/
structure Presentation (I : Type) [LinearOrder I] (R : ℕ → ℕ → Prop) where
  rule : I → Rule I
  finalOrder : Preorder (Raw I)
  earlier : I → Preorder (Raw I)
  final_eq : finalOrder.le = Ext rule univ
  earlier_eq : ∀ i, (earlier i).le = Ext rule (Iio i)
  interp : ∀ i, Interprets R (earlier i) (rule i)

theorem construct [WellFoundedLT I] (R : ℕ → ℕ → Prop)
    (big : ℵ₀ ≤ #I) (pow : #I ^ ℵ₀ = #I) : Nonempty (Presentation I R) := by
  obtain ⟨F,h⟩ := exists_rules R big pow
  obtain ⟨o,ord⟩ := order_exists (A := univ) isLowerSet_univ (fun i _ => h i)
  unfold Correct at h
  choose a e t using h
  exact ⟨F,o,a,ord,e,t⟩

namespace Presentation

variable (C : Presentation I R)

abbrev Poset := Stage C.finalOrder
abbrev Part (i : I) := Stage (C.earlier i)
abbrev Algebra := Completion C.Poset

theorem mono {p q : Raw I} {i j : I} {n a : ℕ} (l : Ext C.rule (Iio i) p q)
    (t : C.rule i q j n a) : C.rule i p j n a := by
  obtain ⟨e,_,spec⟩ := C.interp i
  have le : cond (C.earlier i) p ≤ cond (C.earlier i) q := by
    change (C.earlier i).le p q
    rwa [C.earlier_eq]
  exact (spec _ _ _ _).mpr ((cone_mono le).trans ((spec _ _ _ _).mp t))

theorem copy {p q : Raw I} {A : Set I} (same : ∀ i ∈ A, p.atCoord i = q.atCoord i) :
    Ext C.rule A p q := by
  intro i hi
  simp only [same i hi]
  exact ⟨le_rfl,Finset.Subset.refl _,fun _ _ _ => trivial,fun _ l k => (k.not_ge l).elim⟩

theorem splice {p q r : Raw I} {i : I} {A : Set I}
    (h : Ext C.rule (Iio i) p q) (left : ∀ j < i, r.atCoord j = p.atCoord j)
    (right : ∀ j, j ∉ Iio i → j ∈ A → r.atCoord j = q.atCoord j) :
    Ext C.rule A r q := by
  intro j hj
  by_cases l : j < i
  · simp only [left j l]
    obtain ⟨a,b,c,d⟩ := h _ l
    exact ⟨a,b,c,fun n u v k m =>
      C.mono (C.copy fun t lt => left t (lt_trans lt l)) (d _ u v k m)⟩
  simp only [right j l hj]
  exact ⟨le_rfl,Finset.Subset.refl _,fun _ _ _ => trivial,fun _ a b => (b.not_ge a).elim⟩

theorem graft {o : Preorder (Raw I)} {A : Set I} (ord : o.le = Ext C.rule A)
    (i : I) (q : Stage o) (p : C.Part i) (le : p ≤ cond (C.earlier i) (raw q)) :
    ∃ t ≤ q, cond (C.earlier i) (raw t) ≤ p ∧ (raw t).atCoord i = (raw q).atCoord i := by
  classical
  let f (j : I) := if j < i then (raw p).atCoord j else (raw q).atCoord j
  have fin : {j | f j ≠ blank}.Finite := by
    refine ((raw p).finite.union (raw q).finite).subset fun j h => ?_
    by_cases l : j < i
    · exact Or.inl (by simpa [f,l] using h)
    exact Or.inr (by simpa [f,l] using h)
  let r : Raw I := ⟨f,fin⟩
  have left (j) (l : j < i) : r.atCoord j = (raw p).atCoord j := if_pos l
  refine ⟨cond o r,?_,?_,if_neg (lt_irrefl i)⟩
  · change (C.earlier i).le (raw p) (raw q) at le
    rw [C.earlier_eq] at le
    change o.le r (raw q)
    rw [ord]
    exact C.splice le left (fun _ h _ => if_neg h)
  change (C.earlier i).le r (raw p)
  rw [C.earlier_eq]
  exact C.copy left

theorem project {o : Preorder (Raw I)} {A : Set I} (ord : o.le = Ext C.rule A)
    (i : I) (sub : Iio i ⊆ A) :
    IsProjection (fun p : Stage o => cond (C.earlier i) (raw p)) where
  mono := by
    intro p q l
    change o.le (raw p) (raw q) at l
    change (C.earlier i).le (raw p) (raw q)
    rw [ord] at l
    rw [C.earlier_eq]
    exact l.restrict sub
  dense p := ⟨cond o (raw p),le_rfl⟩
  lift q p le := by
    obtain ⟨t,a,b,_⟩ := C.graft ord i q p le
    exact ⟨t,a,b⟩

theorem projection (i : I) :
    IsProjection (fun p : C.Poset => cond (C.earlier i) (raw p)) :=
  C.project C.final_eq i (subset_univ _)

noncomputable def inc (i : I) := (C.projection i).embed

theorem nested : Monotone (fun i => range (C.inc i)) := by
  rintro i j l _ ⟨a,rfl⟩
  have h := C.project (C.earlier_eq j) i (Iio_subset_Iio l)
  exact ⟨h.embed a,completion_ext fun q => (C.projection j).cone_embed.trans
    (h.cone_embed.trans (C.projection i).cone_embed.symm)⟩

theorem dense [Nonempty I] [NoMaxOrder I] : DenseStages C.inc := by
  intro b pos
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ pos
  obtain ⟨m,hm⟩ := (raw p).finite.bddAbove
  obtain ⟨i,hi⟩ := exists_gt m
  let a := cond (C.earlier i) (raw p)
  have nz : C.inc i (cone a) ≠ ⊥ := fun e =>
    cone_pos a ((C.projection i).injective (e.trans (map_bot _).symm))
  refine ⟨i,cone a,nz,le_trans ?_ l⟩
  apply Heyting.Regular.coe_le_coe.mp
  intro q hq
  apply cone_le.mp
  have below : cone (cond (C.earlier i) (raw q)) ≤ cone a :=
    ((C.projection i).cone_embed (q := q) (b := cone a)).mp (cone_le.mpr hq)
  refine cone_le_of_dense fun r hr => ?_
  have u := (cone_mono ((C.projection i).mono hr)).trans below
  obtain ⟨w,wr,wa⟩ := cone_compat.mp (fun e => cone_pos _ (bot_unique
    ((le_inf le_rfl u).trans_eq e)))
  obtain ⟨t,tr,tw⟩ := (C.projection i).lift r w wr
  refine ⟨t,tr,cone_mono ?_⟩
  have v : (C.earlier i).le (raw t) (raw p) := tw.trans wa
  rw [C.earlier_eq] at v
  change C.finalOrder.le (raw t) (raw p)
  rw [C.final_eq]
  intro j _
  by_cases lt : j < i
  · exact v j lt
  have e : (raw p).atCoord j = blank := by
    by_contra ne
    exact lt ((hm (show j ∈ {k | (raw p).atCoord k ≠ blank} from ne)).trans_lt hi)
  simp [e,blank]

end Presentation

end InfinitaryCombinatorics.Forcing.StemIteration
