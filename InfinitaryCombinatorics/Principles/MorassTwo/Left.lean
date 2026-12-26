import InfinitaryCombinatorics.Principles.MorassTwo.Embeddings

/-! # The left-branching embeddings

Every choice of an arrow at the terminal row yields one left branch.
The action on arrows incident with that row is forced by naturality.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set
universe u

variable {X Y : Type u} [LinearOrder X] [LinearOrder Y]
variable {M : MorassDiagram X Y} {a b c : X}
namespace Embedding

structure FixedBelow (f : Embedding M a b) (i : X) : Prop where
  level : ∀ x, x < i → f.level x = x
  point : ∀ p : Point M, p.level < i → f.point p = p
  arrow : ∀ e : Arrow M, e.dst < i → f.arrow e = e

/-- The two endpoint equalities let the source and target be given
independently of the chosen arrow. -/
def left (t : Arrow M) (s : t.src = a) (d : t.dst = b) : Embedding M a b where
  level i := if i = a then b else i
  point p := if h : p.level = a then t.act p (h.trans s.symm) else p
  arrow e := if h : e.dst = a then e.thenMap t (h.trans s.symm) else e
  strict := by
    intro i _ j hj l
    simp only [ite_eq_right (l.trans_le hj).ne]
    split
    · exact (l.trans_le hj).trans (s ▸ d ▸ t.lt)
    exact l
  top := ite_eq_left rfl
  point_level := by
    intro p _
    by_cases h : p.level = a
    · rw [dite_eq_left h,ite_eq_left h]
      exact d
    rw [dite_eq_right h,ite_eq_right h]
  point_strict := by
    intro p q _ h l
    by_cases e : p.level = a
    · rw [dite_eq_left e,dite_eq_left (h.symm.trans e)]
      exact t.strict ((e.trans s.symm) ▸ p.mem) (((h.symm.trans e).trans s.symm) ▸ q.mem) l
    rw [dite_eq_right e,dite_eq_right (fun t => e (h.trans t))]
    exact l
  source := by
    intro e he
    rw [ite_eq_right (e.lt.trans_le he).ne]
    split <;> rfl
  target := by
    intro e _
    by_cases h : e.dst = a
    · rw [dite_eq_left h,ite_eq_left h]
      exact d
    rw [dite_eq_right h,ite_eq_right h]
  split := by
    intro p l h
    rw [dite_eq_right l.ne]
    exact h
  horizontal := by
    intro e u h hu
    have l := h.trans_lt (u.lt.trans_le hu)
    rw [dite_eq_right l.ne]
    by_cases j : u.dst = a
    · rw [dite_eq_left j,dite_eq_left (show (e.thenMap u h).dst = a from j)]
      exact ⟨h, Arrow.assoc _ _ _ h (j.trans s.symm)⟩
    rw [dite_eq_right j,dite_eq_right (show (e.thenMap u h).dst ≠ a from j)]
    exact ⟨h,rfl⟩
  natural := by
    intro e p q he h
    rw [dite_eq_right (h.1.trans_lt (e.lt.trans_le he)).ne]
    by_cases j : e.dst = a
    · rw [dite_eq_left j,dite_eq_left (h.2.1.trans j)]
      exact h.trans (t.takes_act _ _) _
    rw [dite_eq_right j,dite_eq_right (fun z => j (h.2.1.symm.trans z))]
    exact h
  off_level _ h := ite_eq_right (fun e => h e.le)
  off_point _ h := dite_eq_right (fun e => h e.le)
  off_arrow _ h := dite_eq_right (fun e => h e.le)

theorem left_fixed (t : Arrow M) (s : t.src = a) (d : t.dst = b) :
    (left t s d).FixedBelow a :=
  ⟨fun _ h => ite_eq_right h.ne,fun _ h => dite_eq_right h.ne,fun _ h => dite_eq_right h.ne⟩

theorem left_point (t : Arrow M) (s : t.src = a) (d : t.dst = b)
    {p : Point M} (h : p.level = a) :
    (left t s d).point p = t.act p (h.trans s.symm) := dite_eq_left h

theorem left_arrow (t : Arrow M) (s : t.src = a) (d : t.dst = b)
    {e : Arrow M} (h : e.dst = a) :
    (left t s d).arrow e = e.thenMap t (h.trans s.symm) := dite_eq_left h

/-- The points at the last row and the fixed lower segment force the
action on every arrow, including all arrows ending at the last row. -/
theorem eq_left {f : Embedding M a b} (fix : f.FixedBelow a)
    (t : Arrow M) (s : t.src = a) (d : t.dst = b)
    (endpt : ∀ p : Point M, p.level = a → t.Takes p (f.point p)) : f = left t s d := by
  have w := left_fixed t s d
  have hl : EqOn f.level (left t s d).level (Iic a) := by
    intro i hi
    rcases (show i ≤ a from hi).eq_or_lt with rfl | h
    · exact f.top.trans (left t s d).top.symm
    exact (fix.level _ h).trans (w.level _ h).symm
  have hp (p : Point M) (h : p.level ≤ a) : f.point p = (left t s d).point p := by
    rcases h.eq_or_lt with he|l
    · rw [left_point _ _ _ he]
      exact (endpt p he).unique (t.takes_act _ _)
    exact (fix.point _ l).trans (w.point _ l).symm
  refine ext hl hp ?_
  intro e he
  have l := e.lt.trans_le he
  refine Arrow.ext ((f.source e he).trans ((hl l.le).trans ((left t s d).source e he).symm))
    ((f.target e he).trans ((hl he).trans ((left t s d).target e he).symm)) ?_
  intro y hy
  rw [f.source _ he,fix.level _ l] at hy
  let p : Point M := ⟨e.src,y,hy⟩
  have m := f.natural e _ _ he (e.takes_act p rfl)
  have n := (left t s d).natural e _ _ he (e.takes_act p rfl)
  rw [fix.point p l,hp (e.act p rfl) he] at m
  rw [w.point p l] at n
  exact m.2.2.trans n.2.2.symm

def leftFamily (M : MorassDiagram X Y) (a b : X) : Set (Embedding M a b) :=
  Set.range fun t : Arrow.fibre M a b => left t.val t.property.1 t.property.2

theorem left_injective :
    Function.Injective (fun t : Arrow.fibre M a b => left t.val t.property.1 t.property.2) := by
  intro t r h
  refine Subtype.ext (Arrow.ext (t.property.1.trans r.property.1.symm)
    (t.property.2.trans r.property.2.symm) ?_)
  intro y hy
  let p : Point M := ⟨t.val.src,y,hy⟩
  have e : (left t.val t.property.1 t.property.2).point p =
      (left r.val r.property.1 r.property.2).point p := congrArg (fun g => g.point p) h
  have hp : p.level = a := t.property.1
  rw [left_point _ _ _ hp,left_point _ _ _ hp] at e
  exact congrArg Point.val e

open Cardinal in
theorem left_card (h : a < b) :
    #(leftFamily M a b) = #(M.restrictions a b) :=
  (Cardinal.mk_congr (Equiv.ofInjective _ (left_injective (M := M) (a := a) (b := b))).symm).trans
    (Arrow.fibre_card h)

end Embedding
end InfinitaryCombinatorics.MorassTwo
