import Formalizations.CHBracket.Front

/-!
# A Boolean quotient presentation of the second coordinate

Let h map sets of vertices to the completion of P. A row condition
consists of a condition of P and one second-coordinate condition per
vertex. A comparison of the latter is required on an h-large set
below the new first condition. No choice of a monotone representative
of the quotient is needed.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Forcing
noncomputable section

abbrev Measure (V P : Type) [Preorder P] := BoundedLatticeHom (Set V) (Completion P)
variable {V P R : Type} [Preorder P] [Preorder R] (h : Measure V P)

def Holds (p : P) (s : V → Prop) : Prop := cone p ≤ h {i | s i}

namespace Holds
variable {h} {p q : P} {s t : V → Prop}

theorem all (ok : ∀ i, s i) : Holds h p s := by
  unfold Holds
  rw [show {i | s i} = univ from eq_univ_of_forall ok]
  exact le_top.trans_eq (map_top h).symm

theorem mono (u : Holds h p s) (l : ∀ i, s i → t i) : Holds h p t :=
  le_trans u (OrderHomClass.mono h (show {i | s i} ≤ {i | t i} from fun i => l i))

theorem down (u : Holds h p s) (l : q ≤ p) : Holds h q s := (cone_mono l).trans u

theorem and (u : Holds h p s) (v : Holds h p t) : Holds h p (fun i => s i ∧ t i) := by
  change cone p ≤ h ({i | s i} ⊓ {i | t i})
  rw [map_inf]
  exact le_inf u v

theorem witness (u : Holds h p s) : ∃ i, s i := by
  by_contra! no
  unfold Holds at u
  rw [show {i | s i} = ⊥ from eq_empty_iff_forall_notMem.mpr no,map_bot] at u
  exact cone_pos p (bot_unique u)

theorem finite {A : Type*} [Finite A] {f : A → V → Prop} (u : ∀ a, Holds h p (f a)) :
    Holds h p (fun i => ∀ a, f a i) := by
  have aux (S : Set A) (hs : S.Finite) : Holds h p (fun i => ∀ a ∈ S, f a i) := by
    induction S, hs using Set.Finite.induction_on with
    | empty => exact all fun _ _ he => he.elim
    | @insert a S _ _ ih =>
      refine ((u a).and ih).mono (fun i hi b hb => ?_)
      rcases mem_insert_iff.mp hb with rfl|he
      · exact hi.1
      exact hi.2 b he
  exact (aux univ finite_univ).mono fun _ hi a => hi a (mem_univ a)

end Holds

structure Row (h : Measure V P) (R : Type) where
  first : P
  vals : V → R

namespace Row
variable {h}

instance : Preorder (Row h R) where
  le p q := p.first ≤ q.first ∧ Holds h p.first (fun i => p.vals i ≤ q.vals i)
  le_refl _ := ⟨le_rfl,Holds.all fun _ => le_rfl⟩
  le_trans _ _ _ u v := ⟨u.1.trans v.1,(u.2.and (v.2.down u.1)).mono
    fun _ he => he.1.trans he.2⟩

theorem le_iff {p q : Row h R} :
    p ≤ q ↔ p.first ≤ q.first ∧ Holds h p.first (fun i => p.vals i ≤ q.vals i) := Iff.rfl

def const (h : Measure V P) (a : P × R) : Row h R := ⟨a.1,fun _ => a.2⟩

theorem const_mono (h : Measure V P) : Monotone (const (R := R) h) :=
  fun _ _ he => ⟨he.1,Holds.all fun _ => he.2⟩

theorem const_base (h : Measure V P) [Subsingleton R] [Nonempty R] :
    IsProjection (const (R := R) h) where
  mono := const_mono h
  dense p := ⟨(p.first,Classical.arbitrary R),le_rfl,
    Holds.all fun _ => (Subsingleton.elim _ _).le⟩
  lift p q l := ⟨(q.first,p.2),⟨l.1,le_rfl⟩,le_rfl,
    Holds.all fun _ => (Subsingleton.elim _ _).le⟩

end Row

namespace System
variable {I : Type} [LinearOrder I] (S : System.{0} I)

/-- Existence of a trivial continuation at every longer cut. -/
def Onto : Prop := ∀ {i j} (l : i ≤ j), Function.Surjective (S.cut l)

def product (P : Type) [Preorder P] : System.{0} I where
  P i := P × S.P i
  ord _ := inferInstance
  cut l p := (p.1,S.cut l p.2)
  proj l := {
    mono := fun _ _ le => ⟨le.1,(S.proj l).mono le.2⟩
    dense := fun p => by
      obtain ⟨s,le⟩ := (S.proj l).dense p.2
      exact ⟨(p.1,s),le_rfl,le⟩
    lift := fun q p le => by
      obtain ⟨s,sq,sp⟩ := (S.proj l).lift q.2 p.2 le.2
      exact ⟨(p.1,s),⟨le.1,sq⟩,le_rfl,sp⟩
  }
  refl p := Prod.ext rfl (S.refl _)
  comp l m p := Prod.ext rfl (S.comp l m _)

variable {i j : I}

def restrictRow (l : i ≤ j) (p : Row h (S.P j)) : Row h (S.P i) :=
  ⟨p.first,fun x => S.cut l (p.vals x)⟩

theorem lift_row (ex : S.Exact) (onto : S.Onto) (l : i ≤ j)
    (p : Row h (S.P j)) (q : Row h (S.P i)) (le : q ≤ S.restrictRow h l p) :
    ∃ r ≤ p, S.restrictRow h l r = q := by
  have step (x) : ∃ s, S.cut l s = q.vals x ∧
      (q.vals x ≤ S.cut l (p.vals x) → s ≤ p.vals x) := by
    by_cases ok : q.vals x ≤ S.cut l (p.vals x)
    · obtain ⟨s,hs,eq⟩ := ex l (p.vals x) (q.vals x) ok
      exact ⟨s,eq,fun _ => hs⟩
    obtain ⟨s,eq⟩ := onto l (q.vals x)
    exact ⟨s,eq,fun e => (ok e).elim⟩
  choose v hv sub using step
  exact ⟨⟨q.first,v⟩,⟨le.1,le.2.mono sub⟩,by
    change Row.mk q.first (fun x => S.cut l (v x)) = q
    rw [funext hv]⟩

def rows (ex : S.Exact) (onto : S.Onto) : System.{0} I where
  P i := Row h (S.P i)
  ord _ := inferInstance
  cut l := S.restrictRow h l
  proj l := {
    mono := fun _ _ le => ⟨le.1,le.2.mono fun _ h => (S.proj l).mono h⟩
    dense := fun p => by
      choose v hv using fun x => onto l (p.vals x)
      exact ⟨⟨p.first,v⟩,le_rfl,Holds.all fun x => (hv x).le⟩
    lift := fun p q le => by
      obtain ⟨r,hr,eq⟩ := S.lift_row h ex onto l p q le
      exact ⟨r,hr,eq.le⟩
  }
  refl p := by
    unfold restrictRow
    simp only [S.refl]
  comp l m p := by
    unfold restrictRow
    simp only [S.comp]

theorem rows_exact (ex : S.Exact) (onto : S.Onto) : (S.rows h ex onto).Exact :=
  fun l p q => S.lift_row h ex onto l p q

def rowMarks (ex : S.Exact) (onto : S.Onto) :
    Marks (S.product P) (S.rows h ex onto) where
  mark := Row.const h
  mono := fun {i} => Row.const_mono (R := S.P i) h
  commute _ _ := rfl

theorem rowMarks_base (ex : S.Exact) (onto : S.Onto)
    [Subsingleton (S.P i)] [Nonempty (S.P i)] :
    IsProjection ((S.rowMarks h ex onto).mark (i := i)) :=
  Row.const_base (R := S.P i) h

end System
end
end InfinitaryCombinatorics.Formalizations.CHBracket
