import InfinitaryCombinatorics.Forcing.StemValues
import InfinitaryCombinatorics.Forcing.StageReading

/-! Finite support iterations with a fixed index set for the names of
earlier functions. A rule evaluates a requirement on the earlier part of
a condition. Inactive coordinates in an initial segment are ignored. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

variable {I : Type}

abbrev Cell (I : Type) := Stem.Prefix × Finset I

def blank : Cell I := (⟨0,Fin.elim0⟩,∅)

structure Raw (I : Type) where
  atCoord : I → Cell I
  finite : {i | atCoord i ≠ blank}.Finite

instance : Nonempty (Raw I) := ⟨⟨fun _ => blank,by simp⟩⟩

def digit (a : Cell I) (n : ℕ) (h : n < a.1.1) := a.1.2 ⟨n,h⟩

abbrev Rule (I : Type) := Raw I → I → ℕ → ℕ → Prop

def Ext (F : I → Rule I) (A : Set I) (p q : Raw I) : Prop :=
  ∀ i ∈ A, let a := p.atCoord i
           let b := q.atCoord i
           b.1.1 ≤ a.1.1 ∧ b.2 ⊆ a.2 ∧
           (∀ n (h : n < b.1.1) (k : n < a.1.1), digit a n k = digit b n h) ∧
           ∀ n, b.1.1 ≤ n → ∀ k : n < a.1.1, ∀ j ∈ b.2, F i p j n (digit a n k)

variable {F : I → Rule I} {A : Set I}

theorem Ext.refl (p : Raw I) : Ext F A p p :=
  fun _ _ => ⟨le_rfl,Finset.Subset.refl _,fun _ _ _ => rfl,
    fun _ l k => (k.not_ge l).elim⟩

theorem Ext.restrict {A' : Set I} {p q : Raw I} (h : Ext F A p q)
    (sub : A' ⊆ A) : Ext F A' p q := fun i hi => h i (sub hi)

theorem Ext.trans [LinearOrder I] (init : IsLowerSet A)
    (mono : ∀ i ∈ A, ∀ p q, Ext F (Iio i) p q →
      ∀ j n a, F i q j n a → F i p j n a)
    {p q r : Raw I} (h : Ext F A p q) (l : Ext F A q r) : Ext F A p r := by
  intro i hi
  obtain ⟨x,y,z,w⟩ := h i hi
  obtain ⟨u,v,s,t⟩ := l i hi
  refine ⟨u.trans x,v.trans y,fun n a b =>
    (z n (a.trans_le u) b).trans (s _ _ _),fun n hn k j hj => ?_⟩
  rcases lt_or_ge n (q.atCoord i).1.1 with a | a
  · rw [z _ a k]
    exact mono i hi p q (h.restrict (fun _ lt => init (le_of_lt lt) hi)) j n _ (t _ hn a _ hj)
  exact w n a k j (v hj)

/-- A separate carrier keeps the orders on distinct initial segments apart. -/
def Stage (_o : Preorder (Raw I)) := Raw I

variable {o : Preorder (Raw I)}

instance : Preorder (Stage o) := o
instance : Nonempty (Stage o) := inferInstanceAs (Nonempty (Raw I))

def raw (p : Stage o) : Raw I := p
def cond (o : Preorder (Raw I)) (p : Raw I) : Stage o := p

noncomputable def support (p : Raw I) := p.finite.toFinset

theorem mem_support {p : Raw I} {i : I} : i ∈ support p ↔ p.atCoord i ≠ blank :=
  p.finite.mem_toFinset

theorem size (o : Preorder (Raw I)) (big : ℵ₀ ≤ #I) : #(Stage o) ≤ #I := by
  classical
  haveI : Infinite I := aleph0_le_mk_iff.mp big
  let code (p : Raw I) := (support p).image fun i => (i,p.atCoord i)
  have inj : Function.Injective code := by
    have same (p q : Raw I) (e : code p = code q) (i : I) (hi : p.atCoord i ≠ blank) :
        p.atCoord i = q.atCoord i := by
      have m : (i,p.atCoord i) ∈ code q := e ▸ Finset.mem_image_of_mem
        (fun j => (j,p.atCoord j)) (mem_support.mpr hi)
      obtain ⟨j,_,eq⟩ := Finset.mem_image.mp m
      obtain ⟨rfl,h⟩ := Prod.mk.inj eq
      exact h.symm
    intro p q e
    have eq : p.atCoord = q.atCoord := by
      funext i
      by_cases a : p.atCoord i = blank
      · by_cases b : q.atCoord i = blank
        · exact a.trans b.symm
        exact (same q p e.symm i b).symm
      exact same p q e i a
    cases p
    cases q
    cases eq
    rfl
  change #(Raw I) ≤ #I
  refine (mk_le_of_injective inj).trans ?_
  have pref : #Stem.Prefix ≤ ℵ₀ := mk_le_aleph0_iff.mpr inferInstance
  haveI : Nonempty Stem.Prefix := ⟨⟨0,Fin.elim0⟩⟩
  unfold Cell
  rw [mk_finset_of_infinite,mk_prod,lift_id,lift_id,mk_prod,lift_id,lift_id,
    mk_finset_of_infinite]
  have m : #I * #I = #I := (mul_eq_max big big).trans (max_self _)
  exact (mul_le_mul_right (show #Stem.Prefix * #I ≤ #I from
    (mul_le_mul_left (pref.trans big) _).trans_eq m) _).trans_eq m

private theorem compatible (ord : o.le = Ext F A) {p q : Stage o}
    (same : ∀ i ∈ support (raw p), i ∈ support (raw q) →
      ((raw p).atCoord i).1 = ((raw q).atCoord i).1) : Compatible p q := by
  classical
  let a := (raw p).atCoord
  let b := (raw q).atCoord
  let c (i : I) : Cell I :=
    (if i ∈ support (raw p) then (a i).1 else (b i).1,(a i).2 ∪ (b i).2)
  have fin : {i | c i ≠ blank}.Finite := by
    apply ((raw p).finite.union (raw q).finite).subset
    intro i hi
    by_contra out
    have u : a i = blank := not_not.mp fun h => out (Or.inl h)
    have v : b i = blank := not_not.mp fun h => out (Or.inr h)
    exact hi (by simp [c,u,v,blank])
  let r : Raw I := ⟨c,fin⟩
  have under (t : Raw I) (sub : ∀ i, (t.atCoord i).2 ⊆ (c i).2)
      (eq : ∀ i ∈ support t, (c i).1 = (t.atCoord i).1) : Ext F A r t := by
    intro i _
    by_cases h : i ∈ support t
    · refine ⟨le_of_eq (congrArg Sigma.fst (eq i h).symm),sub i,?_,?_⟩
      · intro n l k
        change (c i).1.2 ⟨n,k⟩ = _
        exact (show ∀ (x y : Stem.Prefix), x = y → ∀ (l : n < y.1) (k : n < x.1),
          x.2 ⟨n,k⟩ = y.2 ⟨n,l⟩ from by rintro x _ rfl _ _; rfl) _ _ (eq _ h) l k
      · intro n l k
        exact (k.not_ge ((congrArg Sigma.fst (eq i h)).le.trans l)).elim
    have e : t.atCoord i = blank := not_not.mp (mt mem_support.mpr h)
    simp [e,blank]
  refine ⟨cond o r,?_,?_⟩
  · change o.le r (raw p)
    rw [ord]
    exact under _ (fun _ => Finset.subset_union_left) (fun i h => if_pos h)
  change o.le r (raw q)
  rw [ord]
  exact under _ (fun _ => Finset.subset_union_right) (fun i h => by
    by_cases m : i ∈ support (raw p)
    · exact (if_pos m).trans (same i m h)
    exact if_neg m)

theorem knaster (ord : o.le = Ext F A) : Knaster (Stage o) := by
  classical
  intro U big
  have card : ℵ₁ ≤ #U := by
    rwa [aleph_one_le_iff,← not_le,le_aleph0_iff_set_countable]
  obtain ⟨T,sub,r,ht,_,delta⟩ := delta_system card (fun p : Stage o => support (raw p))
  let f (p : Stage o) (i : r) := ((raw p).atCoord i.val).1
  have ex : ∃ g : r → Stem.Prefix, ¬ {p ∈ T | f p = g}.Countable := by
    by_contra! h
    have sm : T.Countable := (countable_iUnion h).mono fun p hp =>
      subset_iUnion (fun g => {q ∈ T | f q = g}) (f p) (show p ∈ {q ∈ T | f q = f p} from ⟨hp,rfl⟩)
    exact aleph0_lt_aleph_one.not_ge (ht.symm.le.trans (le_aleph0_iff_set_countable.mpr sm))
  obtain ⟨g,hg⟩ := ex
  refine ⟨{p ∈ T | f p = g},fun _ h => sub h.1,hg,?_⟩
  intro p hp q hq ne
  apply compatible ord
  intro i a b
  have hi : i ∈ (r : Set I) := by
    rw [← delta hp.1 hq.1 ne]
    exact ⟨a,b⟩
  exact congrFun (hp.2.trans hq.2.symm) (⟨i,hi⟩ : r)

end InfinitaryCombinatorics.Forcing.StemIteration
