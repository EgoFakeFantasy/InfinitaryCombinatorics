import InfinitaryCombinatorics.Principles.MorassTwo.Fork

/-! # A translated pair of lower successor rows

Given an incoming lower arrow that takes the first cut to the second
cut, the map on the next row is forced by the two commuting squares.
It is built from actual predecessor labels, with order checked across
the two parts of the row.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set
universe u
variable {X Y : Type u} [LinearOrder X] [LinearOrder Y]
variable {M : MorassDiagram X Y} {i j k : X}

/-- One input arrow and the equality of critical points. -/
structure Slide (F : Fork M i j) (G : Fork M j k) where
  leg : Arrow M
  endpoints : leg ∈ Arrow.fibre M i j
  cut : leg.fn F.cut = G.cut

namespace Slide
variable {F : Fork M i j} {G : Fork M j k} (D : Slide F G)

theorem maps : MapsTo D.leg.fn (M.L i) (M.L j) := by
  have h := D.leg.maps
  rw [D.endpoints.1,D.endpoints.2] at h
  exact h

theorem strict : StrictMonoOn D.leg.fn (M.L i) := by
  have h := D.leg.strict
  rw [D.endpoints.1] at h
  exact h

variable [WellFoundedLT X]

def up (y : Y) : Y := by
  classical
  exact if y ∈ M.L i then D.leg.fn y else G.move.fn (D.leg.fn (F.pred y))

theorem inner {x : Y} (hx : x ∈ M.L i) : D.up x = D.leg.fn x := by
  classical
  exact ite_eq_left hx

theorem outer {x : Y} (hx : x ∉ M.L i) :
    D.up x = G.move.fn (D.leg.fn (F.pred x)) := by
  classical
  exact ite_eq_right hx

theorem up_maps : MapsTo D.up (M.L j) (M.L k) := by
  intro y hy
  by_cases m : y ∈ M.L i
  · rw [D.inner m]
    exact G.incl (D.maps m)
  rw [D.outer m]
  exact G.maps (D.maps (F.outer hy m).1)

theorem high (lo : M.Initial) {x : Y} (hx : x ∈ M.L j) (h : x ∉ M.L i) :
    D.up x ∉ M.L j := by
  obtain ⟨p,l,_⟩ := F.outer hx h
  rw [D.outer h]
  exact G.above lo (D.maps p) (D.cut.symm.trans_le (D.strict.monotoneOn F.mem p l))

theorem up_strict (lo : M.Initial) : StrictMonoOn D.up (M.L j) := by
  intro x hx y hy l
  by_cases m : y ∈ M.L i
  · have n := lo i l.le m
    rw [D.inner n,D.inner m]
    exact D.strict n m l
  by_cases n : x ∈ M.L i
  · rw [D.inner n]
    exact lt_of_not_ge fun h => D.high lo hy m (lo j h (D.maps n))
  obtain ⟨u,_,e⟩ := F.outer hx n
  obtain ⟨v,_,d⟩ := F.outer hy m
  have t : F.pred x < F.pred y := by
    refine lt_of_not_ge fun h => ?_
    have w := F.strict.monotoneOn v u h
    rw [e,d] at w
    exact l.not_ge w
  rw [D.outer n,D.outer m]
  exact G.strict (D.maps u) (D.maps v) (D.strict u v t)

theorem stay_square {x : Y} (hx : x ∈ M.L i) :
    G.stay.fn (D.leg.fn x) = D.up (F.stay.fn x) := by
  rw [F.fixed hx,G.fixed (D.maps hx)]
  exact (D.inner hx).symm

theorem move_square (lo : M.Initial) {x : Y} (hx : x ∈ M.L i) :
    G.move.fn (D.leg.fn x) = D.up (F.move.fn x) := by
  rcases lt_or_ge x F.cut with l|l
  · have v := (D.strict hx F.mem l).trans_eq D.cut
    rw [F.before _ hx l,G.before _ (D.maps hx) v,D.inner hx]
  rw [D.outer (F.above lo hx l),F.pred_move hx]

/-- The target row has the same two parts, and the same incoming arrow
determines the values on each part. -/
theorem unique (u : Y → Y)
    (s : ∀ x ∈ M.L i, u (F.stay.fn x) = G.stay.fn (D.leg.fn x))
    (m : ∀ x ∈ M.L i, u (F.move.fn x) = G.move.fn (D.leg.fn x))
    (lo : M.Initial) : EqOn u D.up (M.L j) := by
  intro y hy
  by_cases h : y ∈ M.L i
  · have e := (s y h).trans (D.stay_square h)
    rw [F.fixed h] at e
    exact e
  obtain ⟨u,_,e⟩ := F.outer hy h
  have z := (m _ u).trans (D.move_square lo u)
  rw [e] at z
  exact z

def point (p : Point M) : Point M :=
  if v : p.level = i then D.leg.act p (v.trans D.endpoints.1.symm)
  else if w : p.level = j then ⟨k,D.up p.val,D.up_maps (w ▸ p.mem)⟩
  else p

theorem point_lo {p : Point M} (h : p.level = i) :
    D.point p = D.leg.act p (h.trans D.endpoints.1.symm) := dite_eq_left h

theorem point_hi {p : Point M} (h : p.level = j) :
    D.point p = ⟨k,D.up p.val,D.up_maps (h ▸ p.mem)⟩ := by
  rw [point,dite_eq_right (fun t => F.step.1.ne (t.symm.trans h)),dite_eq_left h]

def index (i j k x : X) := if x = i then j else k

def arrows (F : Fork M i j) (G : Fork M j k) (e : Arrow M) : Arrow M := by
  classical
  exact if e = F.stay then G.stay else G.move

omit [WellFoundedLT X] in
theorem arrows_stay (F : Fork M i j) (G : Fork M j k) : arrows F G F.stay = G.stay := by
  classical
  exact ite_eq_left rfl

omit [WellFoundedLT X] in
theorem arrows_move (F : Fork M i j) (G : Fork M j k) : arrows F G F.move = G.move := by
  classical
  exact ite_eq_right F.distinct

omit [WellFoundedLT X] in
theorem interval (h : LastBefore i j) {x : X} (m : x ∈ Icc i j) : x = i ∨ x = j := by
  rcases m.2.eq_or_lt with e|l
  · exact .inr e
  exact .inl (le_antisymm (h.2 _ l) m.1)

omit [WellFoundedLT X] in
theorem pair_eq (h : LastBefore i j) {x y : X} (l : i ≤ x) (r : y ≤ j)
    (u : x < y) : x = i ∧ y = j := by
  have p := le_antisymm (h.2 _ (u.trans_le r)) l
  exact ⟨p,(interval h ⟨l.trans u.le,r⟩).resolve_left (fun e => u.ne (p.trans e.symm))⟩

theorem lifted (lo : M.Initial) (e : Arrow M) (l : i ≤ e.src) (r : e.dst ≤ j) :
    Lift M (index i j k) D.point e (arrows F G e) := by
  obtain ⟨s,t⟩ := pair_eq F.step l r e.lt
  have u : arrows F G e ∈ Arrow.fibre M j k := by
    rcases F.cases (e := e) ⟨s,t⟩ with rfl|rfl
    · rw [arrows_stay]
      exact G.left
    rw [arrows_move]
    exact G.right
  constructor
  · rw [u.1,index,ite_eq_left s]
  · rw [u.2,index,ite_eq_right (fun z => F.step.1.ne (z.symm.trans t))]
  intro p q h
  have hp := h.1.trans s
  have hq := h.2.1.trans t
  rw [D.point_lo hp,D.point_hi hq]
  refine ⟨D.endpoints.2.trans u.1.symm,u.2.symm,?_⟩
  change (arrows F G e).fn (D.leg.fn p.val) = D.up q.val
  have m : p.val ∈ M.L i := hp ▸ p.mem
  rw [← h.2.2]
  rcases F.cases (e := e) ⟨s,t⟩ with rfl|rfl
  · rw [arrows_stay]
    exact D.stay_square m
  rw [arrows_move]
  exact D.move_square lo m

/-- The only possible interval arrow lies between the two displayed
rows. Its two choices are both carried onto the next pair. -/
def tail (lo : M.Initial) : Tail M i j k where
  cut := F.step.1
  level := index i j k
  point := D.point
  arrow := arrows F G
  jump := ite_eq_left rfl
  top := ite_eq_right F.step.1.ne'
  strict := by
    intro x hx y hy l
    obtain ⟨rfl,rfl⟩ := pair_eq F.step hx.1 hy.2 l
    simp only [index,ite_eq_right F.step.1.ne']
    exact G.step.1
  onto := by
    intro x hx
    rcases interval G.step hx with h|h
    · exact ⟨i,⟨le_rfl,F.step.1.le⟩,(show index i j k i = j from ite_eq_left rfl).trans h.symm⟩
    exact ⟨j,⟨F.step.1.le,le_rfl⟩,
      (show index i j k j = k from ite_eq_right F.step.1.ne').trans h.symm⟩
  first := by
    refine ⟨D.leg,D.endpoints,fun p h => ?_⟩
    rw [D.point_lo h]
    exact D.leg.takes_act _ _
  point_level := by
    intro p h
    rcases interval F.step h with l|l
    · rw [D.point_lo l,index,ite_eq_left l]
      exact D.endpoints.2
    rw [D.point_hi l,index,ite_eq_right (fun e => F.step.1.ne (e.symm.trans l))]
  point_strict := by
    intro p q h e l
    rcases interval F.step h with m|m
    · have n := e.symm.trans m
      rw [D.point_lo m,D.point_lo n]
      exact D.strict (m ▸ p.mem) (n ▸ q.mem) l
    have n := e.symm.trans m
    rw [D.point_hi m,D.point_hi n]
    exact D.up_strict lo (m ▸ p.mem) (n ▸ q.mem) l
  split := by
    intro p h l u
    have m := le_antisymm (F.step.2 _ l) h
    have z := (F.isSplit lo m).mp u
    rw [D.point_lo m]
    apply (G.isSplit lo D.endpoints.2).mpr
    exact (congrArg D.leg.fn z).trans D.cut
  lift := D.lifted lo
  horizontal := by
    intro e t h l r
    have v := (pair_eq F.step l (h.trans_le (t.lt.le.trans r)) e.lt).2
    exact ((h.symm.trans v).not_lt (t.lt.trans_le r)).elim
  full := by
    intro x y ix xy yj e he
    obtain ⟨rfl,rfl⟩ := pair_eq F.step ix yj xy
    simp only [index,ite_eq_right F.step.1.ne'] at he
    rcases G.cases he with rfl|rfl
    · exact ⟨F.stay,F.left,arrows_stay _ _⟩
    exact ⟨F.move,F.right,arrows_move _ _⟩

/-- A successor amalgamation from an arrow taking one critical point
to the next. No embedding or action on higher labels is an input. -/
theorem amalgamation (lo : M.Initial) : Amalgamation (amalgam (D.tail lo).extend) :=
  (D.tail lo).amalgamation


omit [WellFoundedLT X] in
theorem of_right (lo : M.Initial) {f : Embedding M j k} (h : f.RightAt i)
    (F : Fork M i j) (G : Fork M j k) : Nonempty (Slide F G) := by
  obtain ⟨e,he,t⟩ := h.first
  let p : Point M := ⟨i,F.cut,F.mem⟩
  have m := t p rfl
  have r : (f.point p).level = j := m.2.1.trans he.2
  have v : p.IsSplit := (F.isSplit lo (p := p) rfl).mpr rfl
  exact ⟨⟨e,he,m.2.2.trans ((G.isSplit lo r).mp (f.split p h.lt v))⟩⟩

/-- A complete criterion when the two truncations are consecutive
lower successor levels. A matching lower arrow is both necessary and
sufficient for the existence of an amalgamation. -/
theorem iff_amalgamation (lo : M.Initial) (F : Fork M i j) (G : Fork M j k) :
    Nonempty (Slide F G) ↔ ∃ U : Set (Embedding M j k), Amalgamation U := by
  constructor
  · rintro ⟨d⟩
    exact ⟨_,d.amalgamation lo⟩
  rintro ⟨_,f,x,h,_⟩
  have l : x ≤ i := F.step.2 x h.lt
  have e := l.eq_or_lt.resolve_right fun u =>
    (h.jump.symm.trans_lt (f.strict h.lt.le F.step.1.le u)).not_ge
      (G.step.2 _ (f.lt F.step.1))
  subst x
  exact of_right lo h F G

/-- In particular, equal critical points give the right branch by
using the identity arrow at the cut. -/
theorem of_equal_cut (lo : M.Initial) (e : F.cut = G.cut) :
    ∃ U : Set (Embedding M j k), Amalgamation U :=
  (iff_amalgamation lo F G).mp ⟨⟨F.stay,F.left,(F.fixed F.mem).trans e⟩⟩

end Slide
end InfinitaryCombinatorics.MorassTwo
