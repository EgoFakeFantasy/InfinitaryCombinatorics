import InfinitaryCombinatorics.Principles.MorassTwo.Amalgamation

/-! # Extending a translated tail to a right branch

Only the interval from the cut to the top has to be supplied. Crossing
arrows are factored at the cut. Their images are independent of the
factorization because the point action below the cut is the identity.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set
universe u

variable {X Y : Type u} [LinearOrder X] [LinearOrder Y]
variable (M : MorassDiagram X Y)
variable {a b i : X}

/-- A lift of one arrow along given level and point maps. -/
structure Lift (L : X → X) (P : Point M → Point M) (e t : Arrow M) : Prop where
  source : t.src = L e.src
  target : t.dst = L e.dst
  natural : ∀ p q, e.Takes p q → t.Takes (P p) (P q)

namespace Lift
variable {M} {L : X → X} {P : Point M → Point M} {e d r s : Arrow M}

theorem trans (u : Lift M L P e r) (v : Lift M L P d s) (h : e.dst = d.src) :
    ∃ h' : r.dst = s.src, Lift M L P (e.thenMap d h) (r.thenMap s h') := by
  have j := u.target.trans ((congrArg L h).trans v.source.symm)
  refine ⟨j,u.source,v.target,?_⟩
  intro p q m
  let x := e.act p m.1
  have t : d.Takes x q := by
    refine ⟨h,m.2.1,?_⟩
    exact (e.thenMap_apply d h (m.1 ▸ p.mem)).symm.trans m.2.2
  exact (u.natural _ _ (e.takes_act _ m.1)).trans (v.natural _ _ t) j

theorem unique (u : Lift M L P e r) (v : Lift M L P e s)
    (l : L e.src = e.src) (p : ∀ x : Point M, x.level = e.src → P x = x) : r = s := by
  refine Arrow.ext (u.source.trans v.source.symm) (u.target.trans v.target.symm) ?_
  intro y hy
  rw [u.source,l] at hy
  let x : Point M := ⟨e.src,y,hy⟩
  have z := (u.natural _ _ (e.takes_act x rfl)).2.2.trans
    (v.natural _ _ (e.takes_act x rfl)).2.2.symm
  rw [p x rfl] at z
  exact z

end Lift

/-- Tail data on `[i,a]` only, with a lower arrow entering the translated
copy at `a`. There are no hypotheses on crossing arrows or composites. -/
structure Tail (i a b : X) where
  cut : i < a
  level : X → X
  point : Point M → Point M
  arrow : Arrow M → Arrow M
  jump : level i = a
  top : level a = b
  strict : StrictMonoOn level (Icc i a)
  onto : SurjOn level (Icc i a) (Icc a b)
  first : ∃ t ∈ Arrow.fibre M i a, ∀ p : Point M, p.level = i → t.Takes p (point p)
  point_level : ∀ p : Point M, p.level ∈ Icc i a → (point p).level = level p.level
  point_strict : ∀ p q : Point M, p.level ∈ Icc i a → p.level = q.level →
    p.val < q.val → (point p).val < (point q).val
  split : ∀ p : Point M, i ≤ p.level → p.level < a → p.IsSplit → (point p).IsSplit
  lift : ∀ e : Arrow M, i ≤ e.src → e.dst ≤ a → Lift M level point e (arrow e)
  horizontal : ∀ (e d : Arrow M) (h : e.dst = d.src), i ≤ e.src → d.dst ≤ a →
    ∃ h' : (arrow e).dst = (arrow d).src,
      arrow (e.thenMap d h) = (arrow e).thenMap (arrow d) h'
  full : ∀ x y, i ≤ x → x < y → y ≤ a →
    SurjOn arrow (Arrow.fibre M x y) (Arrow.fibre M (level x) (level y))

namespace Tail
variable {M} (T : Tail M i a b)

def L (x : X) : X := if x ∈ Icc i a then T.level x else x
def P (p : Point M) : Point M := if p.level ∈ Icc i a then T.point p else p

theorem low {x : X} (h : x < i) : T.L x = x := ite_eq_right fun m => h.not_ge m.1
theorem low_point {p : Point M} (h : p.level < i) : T.P p = p :=
  ite_eq_right fun m => h.not_ge m.1

theorem high {x : X} (h : i ≤ x) (u : x ≤ a) : T.L x = T.level x := ite_eq_left ⟨h,u⟩
theorem high_point {p : Point M} (h : i ≤ p.level) (u : p.level ≤ a) :
    T.P p = T.point p := ite_eq_left ⟨h,u⟩

theorem tail_lift (e : Arrow M) (l : i ≤ e.src) (h : e.dst ≤ a) :
    Lift M T.L T.P e (T.arrow e) := by
  have r := T.lift _ l h
  refine ⟨r.source.trans (T.high l (e.lt.le.trans h)).symm,
    r.target.trans (T.high (l.trans e.lt.le) h).symm,?_⟩
  intro x y t
  rw [T.high_point (l.trans_eq t.1.symm) (t.1.trans_le (e.lt.le.trans h)),
      T.high_point ((l.trans e.lt.le).trans_eq t.2.1.symm) (t.2.1.trans_le h)]
  exact r.natural _ _ t

theorem enter_lift (e : Arrow M) (h : e.dst = i) :
    ∃ t, Lift M T.L T.P e t := by
  obtain ⟨r,⟨s,d⟩,u⟩ := T.first
  have l := e.lt.trans_eq h
  refine ⟨e.thenMap r (h.trans s.symm),(T.low l).symm,?_,?_⟩
  · exact d.trans (T.jump.symm.trans ((T.high le_rfl T.cut.le).symm.trans
      (congrArg T.L h.symm)))
  intro p q t
  have z := t.2.1.trans h
  rw [T.low_point (t.1.trans_lt l),
    T.high_point z.ge (z.trans_le T.cut.le)]
  exact t.trans (u q z) _

/-- The only choice needed at a crossing is a factorization supplied
by the original lower diagram. -/
theorem lift_exists (e : Arrow M) (h : e.dst ≤ a) : ∃ t, Lift M T.L T.P e t := by
  rcases lt_or_ge e.src i with l|l
  · rcases lt_trichotomy e.dst i with z|z|z
    · refine ⟨e,(T.low l).symm,(T.low z).symm,?_⟩
      intro p q t
      rw [T.low_point (t.1.trans_lt l),T.low_point (t.2.1.trans_lt z)]
      exact t
    · exact T.enter_lift e z
    obtain ⟨d,t,_,r,s,_,j,w⟩ := e.factor l z
    obtain ⟨v,m⟩ := T.enter_lift d r
    subst e
    obtain ⟨_,p⟩ := m.trans (T.tail_lift t s.ge h) j
    exact ⟨_,p⟩
  exact ⟨_,T.tail_lift e l h⟩

def E (e : Arrow M) : Arrow M :=
  if h : e.dst ≤ a then
    if i ≤ e.src then T.arrow e else Classical.choose (T.lift_exists e h)
  else e

theorem high_arrow {e : Arrow M} (l : i ≤ e.src) (h : e.dst ≤ a) :
    T.E e = T.arrow e := by
  rw [E,dite_eq_left h,ite_eq_left l]

theorem extended_lift (e : Arrow M) (h : e.dst ≤ a) : Lift M T.L T.P e (T.E e) := by
  rw [E,dite_eq_left h]
  split
  · exact T.tail_lift _ ‹_› h
  exact Classical.choose_spec (T.lift_exists e h)

theorem low_arrow {e : Arrow M} (h : e.dst < i) : T.E e = e := by
  have l := e.lt.trans h
  refine (T.extended_lift e (h.trans T.cut).le).unique
    ⟨(T.low l).symm,(T.low h).symm,?_⟩ (T.low l) (fun _ z => T.low_point (z.trans_lt l))
  intro p q t
  rw [T.low_point (t.1.trans_lt l),T.low_point (t.2.1.trans_lt h)]
  exact t

theorem extended_horizontal (e d : Arrow M) (h : e.dst = d.src) (hd : d.dst ≤ a) :
    ∃ h' : (T.E e).dst = (T.E d).src,
      T.E (e.thenMap d h) = (T.E e).thenMap (T.E d) h' := by
  have he := h.trans_le (d.lt.le.trans hd)
  rcases lt_or_ge e.src i with l|l
  · obtain ⟨w,u⟩ := (T.extended_lift e he).trans (T.extended_lift d hd) h
    exact ⟨w,(T.extended_lift (e.thenMap d h) hd).unique u
      (T.low l) (fun _ z => T.low_point (z.trans_lt l))⟩
  have v := (l.trans e.lt.le).trans_eq h
  rw [T.high_arrow l he,T.high_arrow v hd,T.high_arrow (e := e.thenMap d h) l hd]
  exact T.horizontal e d h l hd

/-- Extend the shifted interval by the identity before its cut. -/
def extend : Embedding M a b where
  level := T.L
  point := T.P
  arrow := T.E
  strict := by
    intro x hx y hy l
    rcases lt_or_ge y i with r|r
    · rw [T.low (l.trans r),T.low r]
      exact l
    rw [T.high r hy]
    rcases lt_or_ge x i with m|m
    · rw [T.low m]
      exact (m.trans T.cut).trans_le
        (T.jump.symm.trans_le (T.strict.monotoneOn ⟨le_rfl,T.cut.le⟩ ⟨r,hy⟩ r))
    rw [T.high m hx]
    exact T.strict ⟨m,hx⟩ ⟨r,hy⟩ l
  top := (T.high T.cut.le le_rfl).trans T.top
  point_level := by
    intro p hp
    rcases lt_or_ge p.level i with l|l
    · rw [T.low_point l,T.low l]
    rw [T.high_point l hp,T.high l hp]
    exact T.point_level _ ⟨l,hp⟩
  point_strict := by
    intro p q hp e l
    rcases lt_or_ge p.level i with r|r
    · rw [T.low_point r,T.low_point (e.symm.trans_lt r)]
      exact l
    rw [T.high_point r hp,T.high_point (r.trans_eq e) (e.symm.trans_le hp)]
    exact T.point_strict _ _ ⟨r,hp⟩ e l
  source e h := (T.extended_lift e h).source
  target e h := (T.extended_lift e h).target
  split := by
    intro p l u
    rcases lt_or_ge p.level i with h|h
    · rw [T.low_point h]
      exact u
    rw [T.high_point h l.le]
    exact T.split _ h l u
  horizontal := T.extended_horizontal
  natural e p q h := (T.extended_lift e h).natural p q
  off_level _ h := ite_eq_right (fun t => h t.2)
  off_point _ h := ite_eq_right (fun t => h t.2)
  off_arrow _ h := dite_eq_right h

theorem right : T.extend.RightAt i := by
  refine ⟨T.cut,⟨fun _ h => T.low h,fun _ h => T.low_point h,fun _ h => T.low_arrow h⟩,
    (T.high le_rfl T.cut.le).trans T.jump,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,e⟩ := T.onto hy
    exact ⟨x,hx,(T.high hx.1 hx.2).trans e⟩
  · obtain ⟨t,ht,w⟩ := T.first
    refine ⟨t,ht,fun p h => ?_⟩
    change t.Takes p (T.P p)
    rw [T.high_point h.ge (h.trans_le T.cut.le)]
    exact w p h
  intro x y ix xy ya e he
  change e ∈ Arrow.fibre M (T.L x) (T.L y) at he
  rw [T.high ix (xy.le.trans ya),T.high (ix.trans xy.le) ya] at he
  obtain ⟨d,hd,h⟩ := T.full x y ix xy ya he
  exact ⟨d,hd,(T.high_arrow (ix.trans_eq hd.1.symm) (hd.2.trans_le ya)).trans h⟩

theorem amalgamation : Amalgamation (amalgam T.extend) :=
  ⟨T.extend,i,T.right,rfl⟩

end Tail
end InfinitaryCombinatorics.MorassTwo
