import InfinitaryCombinatorics.Principles.MorassTwo.Stages

/-! # Restricting an embedding at an arbitrary level

The new terminal level stays in the domain. All points on that row,
and all arrows into it, keep their original images.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set Cardinal
universe u

variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y} {a b c d x y z : X}

scoped infixr:70 " ≫ₘ " => Embedding.thenMap

namespace Embedding
variable (f : Embedding M a b) (g : Embedding M b c)

def cut (l : x ≤ a) (e : f.level x = y) : Embedding M x y where
  level i := if i ≤ x then f.level i else i
  point p := if p.level ≤ x then f.point p else p
  arrow r := if r.dst ≤ x then f.arrow r else r
  strict := by
    intro i hi j hj lt
    simp only [ite_eq_left (show i ≤ x from hi),ite_eq_left (show j ≤ x from hj)]
    exact f.strict (le_trans hi l) (le_trans hj l) lt
  top := (ite_eq_left le_rfl).trans e
  point_level := by
    intro p h
    rw [ite_eq_left h,ite_eq_left h,f.point_level _ (h.trans l)]
  point_strict := by
    intro p q h t lt
    rw [ite_eq_left h,ite_eq_left (t.symm.trans_le h)]
    exact f.point_strict _ _ (h.trans l) t lt
  source := by
    intro r h
    rw [ite_eq_left h,ite_eq_left (r.lt.le.trans h),f.source _ (h.trans l)]
  target := by
    intro r h
    rw [ite_eq_left h,ite_eq_left h,f.target _ (h.trans l)]
  split := by
    intro p h v
    rw [ite_eq_left h.le]
    exact f.split p (h.trans_le l) v
  horizontal := by
    intro r t m h
    have q := m.trans_le (t.lt.le.trans h)
    rw [ite_eq_left q,ite_eq_left h,ite_eq_left (show (r.thenMap t m).dst ≤ x from h)]
    exact f.horizontal r t m (h.trans l)
  natural := by
    intro r p q h v
    rw [ite_eq_left h,ite_eq_left (v.1.trans_le (r.lt.le.trans h)),
      ite_eq_left (v.2.1.trans_le h)]
    exact f.natural r p q (h.trans l) v
  off_level _ h := ite_eq_right h
  off_point _ h := ite_eq_right h
  off_arrow _ h := ite_eq_right h

theorem cut_level (l : x ≤ a) (e : f.level x = y) {i} (h : i ≤ x) :
    (f.cut l e).level i = f.level i := ite_eq_left h

theorem cut_point (l : x ≤ a) (e : f.level x = y) {p} (h : p.level ≤ x) :
    (f.cut l e).point p = f.point p := ite_eq_left h

theorem cut_arrow (l : x ≤ a) (e : f.level x = y) {r} (h : r.dst ≤ x) :
    (f.cut l e).arrow r = f.arrow r := ite_eq_left h

theorem cut_top : f.cut le_rfl f.top = f :=
  ext (fun _ h => f.cut_level _ _ h) (fun _ h => f.cut_point _ _ h)
    (fun _ h => f.cut_arrow _ _ h)

theorem cut_cut (l : x ≤ a) (e : f.level x = y) (q : z ≤ x)
    (r : (f.cut l e).level z = d) :
    (f.cut l e).cut q r = f.cut (q.trans l) ((f.cut_level l e q).symm.trans r) := by
  apply ext
  · intro i h
    rw [cut_level _ _ _ h,cut_level _ _ _ (le_trans h q),cut_level _ _ _ h]
  · intro i h
    rw [cut_point _ _ _ h,cut_point _ _ _ (h.trans q),cut_point _ _ _ h]
  intro i h
  rw [cut_arrow _ _ _ h,cut_arrow _ _ _ (h.trans q),cut_arrow _ _ _ h]

theorem cut_then (l : x ≤ a) (e : f.level x = y) (m : y ≤ b) (r : g.level y = z) :
    f.cut l e ≫ₘ g.cut m r = (f ≫ₘ g).cut l
      ((f.then_level g l).trans ((congrArg g.level e).trans r)) := by
  have low {i} (hi : i ≤ x) : f.level i ≤ y :=
    (f.strict.monotoneOn (hi.trans l) l hi).trans_eq e
  apply ext
  · intro i h
    rw [then_level _ _ h,cut_level _ _ _ h,cut_level _ _ _ (low h),
      cut_level _ _ _ h,then_level _ _ (le_trans h l)]
  · intro i h
    rw [then_point _ _ h,cut_point _ _ _ h,
      cut_point _ _ _ ((f.point_level _ (h.trans l)).trans_le (low h)),
      cut_point _ _ _ h,then_point _ _ (h.trans l)]
  intro i h
  rw [then_arrow _ _ h,cut_arrow _ _ _ h,
    cut_arrow _ _ _ ((f.target _ (h.trans l)).trans_le (low h)),
    cut_arrow _ _ _ h,then_arrow _ _ (h.trans l)]

theorem cut_eq_refl (l : x ≤ a) (e : f.level x = x)
    (hl : ∀ i ≤ x, f.level i = i)
    (hp : ∀ p : Point M, p.level ≤ x → f.point p = p)
    (ht : ∀ r : Arrow M, r.dst ≤ x → f.arrow r = r) : f.cut l e = refl M x :=
  ext (fun _ h => (f.cut_level _ _ h).trans (hl _ h))
    (fun _ h => (f.cut_point _ _ h).trans (hp _ h))
    (fun _ h => (f.cut_arrow _ _ h).trans (ht _ h))

theorem left_cut (t : Arrow M) (s : t.src = a) (d : t.dst = b) (h : x < a) :
    (left t s d).cut h.le ((left_fixed t s d).level x h) = refl M x :=
  let u := left_fixed t s d
  cut_eq_refl _ _ _ (fun _ l => u.level _ (l.trans_lt h))
    (fun _ l => u.point _ (l.trans_lt h)) (fun _ l => u.arrow _ (l.trans_lt h))

end Embedding
end InfinitaryCombinatorics.MorassTwo
