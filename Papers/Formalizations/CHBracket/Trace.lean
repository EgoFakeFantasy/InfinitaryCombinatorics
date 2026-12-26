import Formalizations.CHBracket.Quotient

/-!
# Tracing an address chart back to the vertices

An address is specified by the Boolean values of its finite cylinders.
Countable completeness and closedness then give the exact address set
below every condition, even when it has no interior.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Forcing
noncomputable section

variable {P Q V G : Type} [Preorder P] [Preorder Q] {h : Measure V P}

/-- The local forcing Q is a cone of the ambient forcing P. The
definition also allows a dense presentation of this cone. -/
structure Window (Q P : Type) [Preorder Q] [Preorder P] where
  emb : Q → P
  mono : Monotone emb
  refine : ∀ q, ∀ r ≤ emb q, ∃ t ≤ q, emb t ≤ r

namespace Window
variable (W : Window Q P) {q : Q} {s : V → Prop}

theorem holds (u : ∀ t ≤ q, ∃ t' ≤ t, Holds h (W.emb t') s) :
    Holds h (W.emb q) s := by
  apply Holds.of_dense
  intro r lr
  obtain ⟨t,lt,le⟩ := W.refine _ _ lr
  obtain ⟨a,la,e⟩ := u t lt
  exact ⟨_,(W.mono la).trans le,e⟩

theorem meets (u : cone (W.emb q) ⊓ h {i | s i} ≠ ⊥) :
    ∃ r ≤ q, Holds h (W.emb r) s := by
  obtain ⟨p,l,hp⟩ := below_compl
    (p := W.emb q) (a := (h {i | s i})ᶜ) (fun e =>
      u (bot_unique (disjoint_iff_inf_le.mp (le_compl_iff_disjoint_right.mp e))))
  rw [compl_compl] at hp
  obtain ⟨r,lr,le⟩ := W.refine _ _ l
  exact ⟨r,lr,(cone_mono le).trans hp⟩

end Window

structure Trace (h : Measure V P) (W : Window Q P) (J : Chart Q) where
  active : V → Prop
  label : V → Z
  refine : ∀ r, Holds h r active → ∃ q, W.emb q ≤ r
  closed : ∀ q, IsClosed (J.possible q)
  inside : ∀ q x n, J.inside q x n →
    Holds h (W.emb q) (fun i => active i ∧ Close n x (label i))

variable {W : Window Q P} {J : Chart Q}

namespace Trace
variable (L : Trace h W J)

theorem live (q : Q) : Holds h (W.emb q) L.active :=
  (L.inside q default 0 fun _ _ =>
    ⟨fun i e => (Nat.not_lt_zero i e).elim,fun i e => (Nat.not_lt_zero i e).elim⟩).mono
    fun _ e => e.1

theorem approx (q : Q) (n : ℕ) :
    Holds h (W.emb q) (fun i => ∃ y ∈ J.possible q, Close n (L.label i) y) := by
  refine W.holds fun t lt => ?_
  obtain ⟨y,hy,_⟩ := J.away t default
  obtain ⟨r,lr,inside⟩ := J.locate _ _ hy n
  exact ⟨r,lr,(L.inside _ _ _ inside).mono fun _ e => ⟨y,J.mono lt hy,e.2.symm⟩⟩

theorem possible (H : SmallComplete h) (q : Q) :
    Holds h (W.emb q) (fun i => L.label i ∈ J.possible q) := by
  refine (H.countable (L.approx q)).mono fun i u => ?_
  by_contra bad
  obtain ⟨n,hn⟩ := Close.inside ((L.closed q).isOpen_compl.mem_nhds bad)
  obtain ⟨y,hy,e⟩ := u n
  exact hn y e hy

theorem support {q : Q} {z : Z} (u : ∀ n,
    cone (W.emb q) ⊓ h {i | L.active i ∧ Close n z (L.label i)} ≠ ⊥)
    (H : SmallComplete h) : z ∈ J.possible q := by
  by_contra bad
  obtain ⟨n,hn⟩ := Close.inside ((L.closed q).isOpen_compl.mem_nhds bad)
  obtain ⟨i,hi,_,e⟩ := (L.possible H q).witness_below (u n)
  exact hn _ e hi

theorem reflected {q : Q} {x : Z} {n : ℕ}
    (u : Holds h (W.emb q) (fun i => Close n x (L.label i))) : J.inside q x n := by
  intro y hy
  obtain ⟨t,lt,ht⟩ := J.locate q y hy n
  obtain ⟨i,e,_,e'⟩ := ((u.down (W.mono lt)).and (L.inside _ _ _ ht)).witness
  exact e.trans e'.symm

/-- The first address can be restricted by any perfect tree inside
a suitable perfect tree below each q. -/
def FirstSacks (J : Chart Q) : Prop :=
  ∀ q, ∃ T : Sacks.Poset, ∀ S : Sacks.Poset, S ≤ T →
    ∃ r ≤ q, ∀ z ∈ J.possible r, z.1 ∈ S.val

include L in
/-- A dense sequence of closed sets can be met in the same universe.
The index witnessing all ℵ₁ requirements is obtained from the quotient,
so no absoluteness argument for an intermediate extension is required. -/
theorem select [Nonempty Q] (H : SmallComplete h) (first : FirstSacks J) :
    ClosedSelection := by
  intro E _ dense
  let q := Classical.arbitrary Q
  have each (ν : OmegaOne) :
      Holds h (W.emb q) (fun i => ∃ η ≥ ν, (L.label i).1 ∈ E η) := by
    refine W.holds fun t _ => ?_
    obtain ⟨T,hT⟩ := first t
    obtain ⟨η,l,S,le,hS⟩ := dense T ν
    obtain ⟨r,lr,hr⟩ := hT S le
    exact ⟨r,lr,(L.possible H r).mono fun _ e => ⟨η,l,hS (hr _ e)⟩⟩
  obtain ⟨i,hi⟩ := (H size_one.le _ _ each).witness
  refine ⟨(L.label i).1,fun ν => ?_⟩
  obtain ⟨η,l,e⟩ := hi ν
  exact ⟨η,e,l⟩

end Trace
end
end InfinitaryCombinatorics.Formalizations.CHBracket
