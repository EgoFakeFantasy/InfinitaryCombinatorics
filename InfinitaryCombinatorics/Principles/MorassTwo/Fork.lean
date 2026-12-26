import InfinitaryCombinatorics.Principles.MorassTwo.Tail

/-! # Lower successor rows

A fork records the two actual arrows of a lower successor step and its
critical point. The predecessor label is canonical, including where
the two branches overlap.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set Cardinal
universe u
variable {X Y : Type u} [LinearOrder X] [LinearOrder Y]
variable {M : MorassDiagram X Y} {i j k : X}

/-- A normalized presentation of the lower successor axiom. -/
structure Fork (M : MorassDiagram X Y) (i j : X) where
  step : LastBefore i j
  stay : Arrow M
  move : Arrow M
  left : stay ∈ Arrow.fibre M i j
  right : move ∈ Arrow.fibre M i j
  fixed : EqOn stay.fn id (M.L i)
  cut : Y
  mem : cut ∈ M.L i
  before : ∀ x ∈ M.L i, x < cut → move.fn x = x
  out : move.fn cut ∉ M.L i

namespace Fork

theorem exists_of_split (h : LastBefore i j)
    (hid : ∃ f ∈ M.F i j, EqOn f id (M.L i))
    (hs : ∃ f ∈ M.F i j, ∃ d ∈ M.L i, EqOn f id (Iio d) ∧ f d ∉ M.L i) :
    Nonempty (Fork M i j) := by
  obtain ⟨f,hf,e⟩ := hid
  obtain ⟨g,hg,d,m,s,o⟩ := hs
  refine ⟨⟨h,Arrow.ofMap h.1 hf,Arrow.ofMap h.1 hg,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    fun _ hx => (Arrow.ofMap_apply h.1 hf hx).trans (e hx),d,m,
    fun _ hx l => (Arrow.ofMap_apply h.1 hg hx).trans (s l),?_⟩⟩
  rw [Arrow.ofMap_apply _ _ m]
  exact o

theorem exists_of_simplified [WellFoundedLT X] [WellFoundedLT Y] [OrderBot X] [OrderTop X]
    {κ : Cardinal.{u}} (s : M.Simplified κ) (h : LastBefore i j) :
    Nonempty (Fork M i j) :=
  exists_of_split h (s.split _ _ h).1 (s.split _ _ h).2

variable (F : Fork M i j)

theorem distinct : F.move ≠ F.stay := by
  intro eq
  apply F.out
  rw [eq,F.fixed F.mem]
  exact F.mem

theorem rep {e : Arrow M} (h : e ∈ Arrow.fibre M i j) :
    ∃ g ∈ M.F i j, EqOn e.fn g (M.L i) := by
  obtain ⟨s,d⟩ := h
  rw [← s,← d]
  exact e.rep

theorem cases {e : Arrow M} (h : e ∈ Arrow.fibre M i j) : e = F.stay ∨ e = F.move := by
  obtain ⟨t,_,_,all⟩ := M.successor F.step
  obtain ⟨f,hf,r⟩ := rep F.right
  have q := (all f hf).resolve_left fun u => F.out (by rw [r F.mem,u F.mem]; exact F.mem)
  obtain ⟨g,hg,s⟩ := rep h
  rcases all g hg with z|z
  · refine .inl (Arrow.ext (h.1.trans F.left.1.symm) (h.2.trans F.left.2.symm) ?_)
    rw [h.1]
    exact s.trans (z.trans F.fixed.symm)
  refine .inr (Arrow.ext (h.1.trans F.right.1.symm) (h.2.trans F.right.2.symm) ?_)
  rw [h.1]
  exact s.trans (z.trans (r.trans q).symm)

theorem maps : MapsTo F.move.fn (M.L i) (M.L j) := by
  have h := F.move.maps
  rw [F.right.1,F.right.2] at h
  exact h

theorem strict : StrictMonoOn F.move.fn (M.L i) := by
  have h := F.move.strict
  rw [F.right.1] at h
  exact h

include F in
theorem incl : M.L i ⊆ M.L j := by
  intro x hx
  have h := F.stay.maps (show x ∈ M.L F.stay.src from F.left.1.symm ▸ hx)
  rw [F.left.2,F.fixed hx] at h
  exact h

theorem above (lo : M.Initial) {x : Y} (hx : x ∈ M.L i) (l : F.cut ≤ x) :
    F.move.fn x ∉ M.L i := fun m =>
  F.out (lo i (F.strict.monotoneOn F.mem hx l) m)

theorem isSplit (lo : M.Initial) {p : Point M} (hp : p.level = i) :
    p.IsSplit ↔ p.val = F.cut := by
  unfold Point.IsSplit
  rw [hp]
  have hm : p.val ∈ M.L i := hp ▸ p.mem
  constructor
  · rintro ⟨k,hk,g,hg,b,u⟩
    have e : j = k := by
      rcases lt_trichotomy j k with l|rfl|l
      · exact (F.step.1.not_ge (hk.2 j l)).elim
      · rfl
      exact (hk.1.not_ge (F.step.2 k l)).elim
    subst k
    have z : Arrow.ofMap hk.1 hg = F.move :=
      (F.cases (e := Arrow.ofMap hk.1 hg) ⟨rfl,rfl⟩).resolve_left fun m =>
        u (by rw [← Arrow.ofMap_apply hk.1 hg hm,m,F.fixed hm]; exact hm)
    apply le_antisymm
    · exact le_of_not_gt fun l => F.out
        (by rw [← z,Arrow.ofMap_apply hk.1 hg F.mem,b l]; exact F.mem)
    exact le_of_not_gt fun l => u
      (by rw [← Arrow.ofMap_apply hk.1 hg hm,z,F.before _ hm l]; exact hm)
  intro h
  obtain ⟨g,hg,e⟩ := rep F.right
  rw [h]
  refine ⟨j,F.step,g,hg,?_,?_⟩
  · intro x hx
    have m := lo i (le_of_lt hx) F.mem
    exact (e m).symm.trans (F.before _ m hx)
  rw [← e F.mem]
  exact F.out

variable [WellFoundedLT X]

include F in
theorem predecessor {y : Y} (hy : y ∈ M.L j) : ∃ x, M.Edge i x j y :=
  M.ancestor F.step.1 hy

def pred (y : Y) : Y := by
  classical
  exact if h : y ∈ M.L j then Classical.choose (F.predecessor h) else y

theorem edge {y : Y} (hy : y ∈ M.L j) : M.Edge i (F.pred y) j y := by
  classical
  rw [pred,dite_eq_left hy]
  exact Classical.choose_spec (F.predecessor hy)

theorem pred_move {x : Y} (hx : x ∈ M.L i) : F.pred (F.move.fn x) = x := by
  obtain ⟨_,h,g,hg,e⟩ := F.edge (F.maps hx)
  obtain ⟨f,hf,d⟩ := rep F.right
  exact M.step_unique F.step hg hf h hx (e.trans (d hx))

theorem outer {y : Y} (hy : y ∈ M.L j) (u : y ∉ M.L i) :
    F.pred y ∈ M.L i ∧ F.cut ≤ F.pred y ∧ F.move.fn (F.pred y) = y := by
  obtain ⟨_,h,g,hg,e⟩ := F.edge hy
  have h' : (Arrow.ofMap F.step.1 hg).fn (F.pred y) = y :=
    (Arrow.ofMap_apply _ hg h).trans e
  rcases F.cases (e := Arrow.ofMap F.step.1 hg) ⟨rfl,rfl⟩ with w|w
  · rw [w,F.fixed h] at h'
    exact (u (h' ▸ h)).elim
  rw [w] at h'
  refine ⟨h,le_of_not_gt ?_,h'⟩
  intro l
  rw [F.before _ h l] at h'
  exact u (h' ▸ h)

end Fork
end InfinitaryCombinatorics.MorassTwo
