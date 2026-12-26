import InfinitaryCombinatorics.Principles.MorassTwo.Arrows

/-! # Embeddings of truncated gap-one diagrams

The three functions have the domains in Irrgang §2. Using the identity
outside a truncation makes equality extensional on that truncation.
Horizontal composition means composition of arrows in the lower diagram.
Vertical composition means composition of whole embeddings.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set
universe u

variable {X Y : Type u} [LinearOrder X] [LinearOrder Y]
variable (M : MorassDiagram X Y) (a b : X)

/-- Irrgang's six conditions on an embedding from the truncation at
`a` to the truncation at `b`, including the action at the terminal level. -/
structure Embedding where
  level : X → X
  point : Point M → Point M
  arrow : Arrow M → Arrow M
  strict : StrictMonoOn level (Iic a)
  top : level a = b
  point_level : ∀ p : Point M, p.level ≤ a → (point p).level = level p.level
  point_strict : ∀ p q : Point M, p.level ≤ a → p.level = q.level →
    p.val < q.val → (point p).val < (point q).val
  source : ∀ e : Arrow M, e.dst ≤ a → (arrow e).src = level e.src
  target : ∀ e : Arrow M, e.dst ≤ a → (arrow e).dst = level e.dst
  split : ∀ p : Point M, p.level < a → p.IsSplit → (point p).IsSplit
  horizontal : ∀ (e d : Arrow M) (h : e.dst = d.src), d.dst ≤ a →
    ∃ h' : (arrow e).dst = (arrow d).src,
      arrow (e.thenMap d h) = (arrow e).thenMap (arrow d) h'
  natural : ∀ (e : Arrow M) (p q : Point M), e.dst ≤ a → e.Takes p q → (arrow e).Takes (point p) (point q)
  off_level : ∀ i, ¬ i ≤ a → level i = i
  off_point : ∀ p : Point M, ¬ p.level ≤ a → point p = p
  off_arrow : ∀ e : Arrow M, ¬ e.dst ≤ a → arrow e = e

namespace Embedding
variable {M a b} {c d : X}

theorem ext {f g : Embedding M a b} (l : EqOn f.level g.level (Iic a))
    (p : ∀ x : Point M, x.level ≤ a → f.point x = g.point x)
    (r : ∀ e : Arrow M, e.dst ≤ a → f.arrow e = g.arrow e) : f = g := by
  have hl : f.level = g.level := by
    funext i
    by_cases h : i ≤ a
    · exact l h
    exact (f.off_level i h).trans (g.off_level i h).symm
  have hp : f.point = g.point := by
    funext x
    by_cases h : x.level ≤ a
    · exact p x h
    exact (f.off_point x h).trans (g.off_point x h).symm
  have hr : f.arrow = g.arrow := by
    funext e
    by_cases h : e.dst ≤ a
    · exact r e h
    exact (f.off_arrow e h).trans (g.off_arrow e h).symm
  cases f
  cases g
  cases hl
  cases hp
  cases hr
  rfl

variable (f : Embedding M a b)

theorem le {i : X} (hi : i ≤ a) : f.level i ≤ b :=
  (f.strict.monotoneOn hi le_rfl hi).trans_eq f.top

theorem lt {i : X} (hi : i < a) : f.level i < b :=
  (f.strict hi.le le_rfl hi).trans_eq f.top

theorem point_le {p : Point M} (h : p.level ≤ a) : (f.point p).level ≤ b :=
  (f.point_level p h).trans_le (f.le h)

theorem arrow_le {e : Arrow M} (h : e.dst ≤ a) : (f.arrow e).dst ≤ b :=
  (f.target e h).trans_le (f.le h)

theorem point_inj {p q : Point M} (hp : p.level ≤ a) (hq : q.level ≤ a)
    (e : f.point p = f.point q) : p = q := by
  have h := f.strict.injOn hp hq
    ((f.point_level p hp).symm.trans ((congrArg Point.level e).trans (f.point_level q hq)))
  apply Point.ext h
  exact le_antisymm (le_of_not_gt fun l =>
    (f.point_strict q p hq h.symm l).ne (congrArg Point.val e.symm))
    (le_of_not_gt fun l => (f.point_strict p q hp h l).ne (congrArg Point.val e))

/-- Arrow injectivity is a consequence of the commuting squares, not
an added assumption about the third component. -/
theorem arrow_inj {e t : Arrow M} (he : e.dst ≤ a) (ht : t.dst ≤ a)
    (h : f.arrow e = f.arrow t) : e = t := by
  have s := f.strict.injOn (e.lt.le.trans he) (t.lt.le.trans ht)
    ((f.source e he).symm.trans ((congrArg Arrow.src h).trans (f.source t ht)))
  have z := f.strict.injOn he ht
    ((f.target e he).symm.trans ((congrArg Arrow.dst h).trans (f.target t ht)))
  refine Arrow.ext s z ?_
  intro x hx
  let p : Point M := ⟨e.src,x,hx⟩
  have m := f.natural e _ _ he (e.takes_act p rfl)
  have n := f.natural t _ _ ht (t.takes_act p s)
  rw [h] at m
  exact congrArg Point.val (f.point_inj (p := e.act p rfl) (q := t.act p s) he ht (m.unique n))

def refl (M : MorassDiagram X Y) (a : X) : Embedding M a a where
  level := id
  point := id
  arrow := id
  strict := fun _ _ _ _ h => h
  top := rfl
  point_level _ _ := rfl
  point_strict _ _ _ _ h := h
  source _ _ := rfl
  target _ _ := rfl
  split _ _ h := h
  horizontal _ _ h _ := ⟨h,rfl⟩
  natural _ _ _ _ h := h
  off_level _ _ := rfl
  off_point _ _ := rfl
  off_arrow _ _ := rfl

variable (g : Embedding M b c)

/-- The vertical composite, in diagram order. -/
def thenMap : Embedding M a c where
  level i := if i ≤ a then g.level (f.level i) else i
  point p := if p.level ≤ a then g.point (f.point p) else p
  arrow e := if e.dst ≤ a then g.arrow (f.arrow e) else e
  strict := by
    intro i hi j hj l
    simp only [ite_eq_left (show i ≤ a from hi),ite_eq_left (show j ≤ a from hj)]
    exact g.strict (f.le hi) (f.le hj) (f.strict hi hj l)
  top := by rw [ite_eq_left le_rfl,f.top,g.top]
  point_level := by
    intro p hp
    rw [ite_eq_left hp, ite_eq_left hp, g.point_level _ (f.point_le hp),f.point_level _ hp]
  point_strict := by
    intro p q hp h l
    have hq : q.level ≤ a := h ▸ hp
    rw [ite_eq_left hp,ite_eq_left hq]
    exact g.point_strict _ _ (f.point_le hp)
      ((f.point_level _ hp).trans ((congrArg f.level h).trans (f.point_level _ hq).symm))
      (f.point_strict _ _ hp h l)
  source := by
    intro e he
    rw [ite_eq_left he,ite_eq_left (e.lt.le.trans he),g.source _ (f.arrow_le he),f.source _ he]
  target := by
    intro e he
    rw [ite_eq_left he,ite_eq_left he,g.target _ (f.arrow_le he),f.target _ he]
  split := by
    intro p l s
    rw [ite_eq_left l.le]
    exact g.split _ ((f.point_level p l.le).trans_lt (f.lt l)) (f.split _ l s)
  horizontal := by
    intro e t h ht
    have he : e.dst ≤ a := h.trans_le (t.lt.le.trans ht)
    simp only [ite_eq_left he,ite_eq_left ht,ite_eq_left (show (e.thenMap t h).dst ≤ a from ht)]
    obtain ⟨w,z⟩ := f.horizontal _ _ h ht
    rw [z]
    exact g.horizontal _ _ w (f.arrow_le ht)
  natural := by
    intro e p q he h
    rw [ite_eq_left he,ite_eq_left (h.1.trans_le (e.lt.le.trans he)),ite_eq_left (h.2.1.trans_le he)]
    exact g.natural _ _ _ (f.arrow_le he) (f.natural _ _ _ he h)
  off_level _ h := ite_eq_right h
  off_point _ h := ite_eq_right h
  off_arrow _ h := ite_eq_right h

theorem then_level {i : X} (h : i ≤ a) : (f.thenMap g).level i = g.level (f.level i) :=
  ite_eq_left h

theorem then_point {p : Point M} (h : p.level ≤ a) :
    (f.thenMap g).point p = g.point (f.point p) := ite_eq_left h

theorem then_arrow {e : Arrow M} (h : e.dst ≤ a) :
    (f.thenMap g).arrow e = g.arrow (f.arrow e) := ite_eq_left h

theorem refl_then : (refl M a).thenMap f = f :=
  ext (fun _ h => then_level _ _ h) (fun _ h => then_point _ _ h) (fun _ h => then_arrow _ _ h)

theorem then_refl : f.thenMap (refl M b) = f :=
  ext (fun _ h => then_level _ _ h) (fun _ h => then_point _ _ h) (fun _ h => then_arrow _ _ h)

theorem assoc (r : Embedding M c d) :
    (f.thenMap g).thenMap r = f.thenMap (g.thenMap r) := by
  apply ext
  · intro i hi
    rw [then_level _ _ hi,then_level _ _ hi,then_level _ _ hi,then_level _ _ (f.le hi)]
  · intro p hp
    rw [then_point _ _ hp,then_point _ _ hp,then_point _ _ hp,then_point _ _ (f.point_le hp)]
  intro e he
  rw [then_arrow _ _ he,then_arrow _ _ he,then_arrow _ _ he,then_arrow _ _ (f.arrow_le he)]

end Embedding
end InfinitaryCombinatorics.MorassTwo
