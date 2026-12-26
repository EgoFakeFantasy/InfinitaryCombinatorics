import InfinitaryCombinatorics.StrongGuessing.Trials

/-! # Assembling the refined square

Assign the same trial to every row in a coherent piece. First trim
to the accepted gaps, then choose isolated points in those gaps.
A successful long row gives all shorter limit order types by coherence.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


variable {p : X → Trial κ X}

def marked (C : X → Set X) (p : X → Trial κ X) (z : X) := (p z).marks (C z)

def kept (C : X → Set X) (p : X → Trial κ X) := trim C (marked C p)

def transform (C : X → Set X) (p : X → Trial κ X) (z : X) :=
  (p z).move (C z) (kept C p z)

def refineRows (C : X → Set X) (p : X → Trial κ X) :=
  moved (kept C p) (transform C p)

namespace Stable
variable (h : Stable C p)
include h

omit [WellFoundedLT X] in
theorem markedRows (c : CoherentClubs C) : Marks C (marked C p) := by
  constructor
  · rintro z _ x ⟨_,_,t⟩
    exact t.1.1
  intro z l y yz a
  rw [marked,marked,h _ l _ yz a,c.2 _ l _ yz a,(p z).marks_cut a]

theorem keptRows (c : SquareRows κ C) : SquareRows κ (kept C p) :=
  (h.markedRows c.clubs).square c

theorem transformRows (c : CoherentClubs C) : GapMap (kept C p) (transform C p) := by
  have b := h.markedRows c
  refine ⟨fun _ _ _ _ => Trial.lower ..,?_,?_,?_⟩
  · intro z l x _ y n d
    exact (p z).upper _ (b.subset c l n) d
  · intro z _ x _ a
    rw [transform,Trial.move,ite_eq_left a]
  intro z l y yz a x _ xy
  have old := strictLimitPoints_mono (b.subset c l) a
  have k : kept C p y = kept C p z ∩ Iio y := (b.coherent c).2 z l y yz a
  rw [transform,transform,h _ l _ yz old,c.2 _ l _ yz old,k,(p z).move_cut old xy]

theorem refineSquare (c : SquareRows κ C) : SquareRows κ (refineRows C p) :=
  (h.transformRows c.clubs).square (h.keptRows c)

theorem wins (c : SquareRows κ C) {a : Targets κ X} (l : Limit z)
    (inClub : C z ⊆ a.club) (cof : z ∈ StrictLimitPoints ((p z).marks (C z)))
    (win : (p z).successful (C z) a) :
    Hits a (refineRows C p z) ∧ typeLT ((p z).marks (C z)) ≤ typeLT (refineRows C p z) := by
  have sub := (h.markedRows c.clubs).subset c.clubs l
  have move := h.transformRows c.clubs
  have eq : kept C p z = PCF.closeRow ((p z).marks (C z)) z := by
    rw [kept,trim,ite_eq_left (show z ∈ StrictLimitPoints (marked C p z) from cof)]
    rfl
  have inc : (p z).marks (C z) ⊆ kept C p z := by
    rw [eq]
    exact fun _ m => ⟨Or.inl m,(c.clubs.1 _ l).1 ((h.markedRows c.clubs).sub _ l m)⟩
  constructor
  · apply move.hits l (sub.trans inClub)
    intro x y r
    apply (p z).win win ((h.keptRows c).short _ l) r
    have k := r.2.1
    rw [eq] at k
    exact k.1.resolve_right (fun a => r.isolated (strictLimitPoints_mono inc a))
  exact (type_mono inc).trans (move.length l).ge

end Stable

/-- At a regular predecessor one can keep every mark of a small
row. The second alternative only needs cofinally many marks. -/
def Rich (κ : Cardinal.{u}) (δ : Ordinal.{u}) (z : X) (s : Set X) : Prop :=
  #s < κ ∧ ((κ.IsRegular ∧ δ ≤ typeLT s) ∨
    (κ.ord.cof < Order.cof (Iio z) ∧ δ.card < Order.cof (Iio z)))

def CapturesClubs (κ : Cardinal.{u}) (C : X → Set X) (S : Set X) (δ : Ordinal.{u}) : Prop :=
  ∀ D, IsClub D → ∃ z ∈ S, Limit z ∧ C z ⊆ D ∧ Rich κ δ z (C z)

def Solves (C : X → Set X) (S : Set X) (δ : Ordinal.{u}) (q : Trial κ X) : Prop :=
  ∀ a : Targets κ X, ∃ z ∈ S, Limit z ∧ C z ⊆ a.club ∧
    z ∈ StrictLimitPoints (q.marks (C z)) ∧ δ ≤ typeLT (q.marks (C z)) ∧ q.successful (C z) a

def SplitSquare (κ : Cardinal.{u}) (X : Type u) [LinearOrder X] [WellFoundedLT X] : Prop :=
  ∃ (C : X → Set X) (I : Type u) (e : X → I) (b : I → Ordinal.{u}),
    SquareRows κ C ∧ Stable C e ∧
    ∀ θ < κ.ord, ∃ i, θ ≤ b i ∧ CapturesClubs κ C {z | e z = i} (b i)

theorem SplitSquare.refine (h : SplitSquare κ X)
    (solve : ∀ (C : X → Set X) (S : Set X) (δ : Ordinal.{u}), SquareRows κ C →
      CapturesClubs κ C S δ → ∃ q : Trial κ X, Solves C S δ q) :
    ∃ D : X → Set X, OstaszewskiRows κ D := by
  obtain ⟨B,I,e,b,c,g,f⟩ := h
  have ex (i : I) : ∃ q : Trial κ X, CapturesClubs κ B {z | e z = i} (b i) →
      Solves B {z | e z = i} (b i) q := by
    by_cases r : CapturesClubs κ B {z | e z = i} (b i)
    · obtain ⟨q,t⟩ := solve _ _ _ c r
      exact ⟨q,fun _ => t⟩
    exact ⟨⟨fun _ => ∅,∅,fun x _ => x⟩,fun a => (r a).elim⟩
  choose q hq using ex
  let p z := q (e z)
  have stable : Stable B p := fun z l y yz a => congrArg q (g _ l _ yz a)
  have rows := stable.refineSquare c
  refine ⟨_,rows,?_⟩
  intro a θ lt lim
  obtain ⟨i,d,r⟩ := f _ lt
  obtain ⟨z,m,l,k,t,w⟩ := hq i r a
  change e z = i at m
  subst i
  obtain ⟨win,len⟩ := stable.wins c l k t w.2
  exact win.realizes rows.clubs l (d.trans (w.1.trans len)) lim

end InfinitaryCombinatorics.StrongGuessing
