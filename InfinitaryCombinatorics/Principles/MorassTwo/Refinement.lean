import InfinitaryCombinatorics.Principles.MorassTwo.Bounded

/-! # Common refinements of bounded pieces

A piece is an embedding into a proper lower row. Refinement means
factoring it through the initial segment of an upper embedding and a
larger piece. Equality here sees the full source, including its last
row and the incoming arrows.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set Cardinal
universe u

variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y} {a b c d x y z : X}

namespace Embedding

structure Fits (p : Embedding M x y) (q : Embedding M z d) (f : Embedding M a b)
    (h : x ≤ a) : Prop where
  le : f.level x ≤ z
  eq : q.level (f.level x) = y
  comm : p = f.cut h rfl ≫ₘ q.cut le eq

variable {p : Embedding M x y} {q : Embedding M z d} {f : Embedding M a b} {h : x ≤ a}

theorem Fits.arrow (u : p.Fits q f h) (r : Arrow M) (l : r.dst ≤ x) :
    (f.arrow r).dst ≤ z ∧ p.arrow r = q.arrow (f.arrow r) := by
  have m := (f.target _ (l.trans h)).trans_le
    (f.strict.monotoneOn (l.trans h) h l)
  refine ⟨m.trans u.le,?_⟩
  rw [u.comm,then_arrow _ _ l,cut_arrow _ _ _ l,cut_arrow _ _ _ m]

theorem Fits.restrict {i j t : X} (u : p.Fits q f h) (l : i ≤ x)
    (e : p.level i = j) (w : f.level i = t) :
    ∃ m : t ≤ z, ∃ v : q.level t = j, p.cut l e = f.cut (l.trans h) w ≫ₘ q.cut m v := by
  have m := w.symm.trans_le (f.strict.monotoneOn (l.trans h) h l)
  have v : q.level t = j := by
    rw [← w]
    rw [u.comm,then_level _ _ l,cut_level _ _ _ l,cut_level _ _ _ (w.trans_le m)] at e
    exact e
  refine ⟨m.trans u.le,v,?_⟩
  have a := (f.cut_level h rfl l).trans w
  have b := (q.cut_level u.le u.eq m).trans v
  have law := cut_then (f.cut h rfl) (q.cut u.le u.eq) l a m b
  rw [cut_cut,cut_cut] at law
  rw [law]
  apply ext
  · intro r hr
    rw [cut_level _ _ _ hr,cut_level _ _ _ hr]
    exact congrArg (fun g => g.level r) u.comm
  · intro r hr
    rw [cut_point _ _ _ hr,cut_point _ _ _ hr]
    exact congrArg (fun g => g.point r) u.comm
  intro r hr
  rw [cut_arrow _ _ _ hr,cut_arrow _ _ _ hr]
  exact congrArg (fun g => g.arrow r) u.comm

theorem Fits.trans {i j : X} {r : Embedding M i j} {g : Embedding M b c} {k : z ≤ b}
    (u : p.Fits q f h) (v : q.Fits r g k) : p.Fits r (f ≫ₘ g) h := by
  obtain ⟨m,e,a⟩ := v.restrict u.le u.eq (f.then_level g h).symm
  refine ⟨m,e,?_⟩
  rw [u.comm,a,← assoc,cut_then]

end Embedding
open Embedding
variable [OrderTop X] (S : Stages M A)

/-- Directed bounded pieces, with exact coverage in all three sorts. -/
structure Atlas where
  P : ∀ (_ : A) (x y : X), Set (Embedding M x y)
  low : ∀ {i x y p}, p ∈ P i x y → x < S.θ i
  proper : ∀ {i x y p}, p ∈ P i x y → y < ⊤
  cut : ∀ {i x y p}, p ∈ P i x y → ∀ {a b} (l : a ≤ x) (e : p.level a = b), p.cut l e ∈ P i a b
  joint : ∀ {i j x y z d p q}, ∀ (hp : p ∈ P i x y) (hq : q ∈ P j z d) (o : A),
    ∃ k, i < k ∧ j < k ∧ o < k ∧ ∃ a b, ∃ r ∈ P k a b,
      (∃ f ∈ S.F i k, Fits p r f (low hp).le) ∧ (∃ g ∈ S.F j k, Fits q r g (low hq).le)
  level : ∀ y : X, y < ⊤ → ∃ i x, (P i x y).Nonempty
  point : ∀ v : Point M, v.level < ⊤ →
    ∃ i x, ∃ p ∈ P i x v.level, ∃ u : Point M, u.level = x ∧ p.point u = v
  arrow : ∀ t : Arrow M, t.dst < ⊤ →
    ∃ i x, ∃ p ∈ P i x t.dst, ∃ r : Arrow M, r.dst = x ∧ p.arrow r = t

namespace Atlas
variable {S} (R : Atlas S)
variable {i j k : A} {p : Embedding M x y} {q : Embedding M z d}

/-- A local piece and a prescribed proper lower arrow occur together. -/
theorem capture (hp : p ∈ R.P i x y) (t : Arrow M) (h : t.dst < ⊤) (o : A) :
    ∃ j, i < j ∧ o < j ∧ ∃ a b, ∃ r ∈ R.P j a b, ∃ f ∈ S.F i j,
      Fits p r f (R.low hp).le ∧ r.Covers (.arrow t) := by
  obtain ⟨k,z,q,hq,s,l,e⟩ := R.arrow t h
  obtain ⟨j,ij,_,oj,a,b,r,hr,⟨f,hf,u⟩,g,_,v⟩ := R.joint hp hq o
  obtain ⟨m,n⟩ := v.arrow s l.le
  exact ⟨j,ij,oj,a,b,r,hr,f,hf,u,g.arrow s,m,n.symm.trans e⟩

/-- The two given images coincide at their last coordinate. Cut the
common refinement exactly there. -/
theorem align {q : Embedding M z y} (hp : p ∈ R.P i x y) (hq : q ∈ R.P j z y) (o : A) :
    ∃ k, i < k ∧ j < k ∧ o < k ∧ ∃ a, ∃ r ∈ R.P k a y,
      (∃ f ∈ S.F i k, ∃ e : f.level x = a, p = f.cut (R.low hp).le e ≫ₘ r) ∧
      (∃ g ∈ S.F j k, ∃ e : g.level z = a, q = g.cut (R.low hq).le e ≫ₘ r) := by
  obtain ⟨k,ik,jk,ok,a,b,r,hr,⟨f,hf,u⟩,g,hg,v⟩ := R.joint hp hq o
  have eq := r.strict.injOn v.le u.le (v.eq.trans u.eq.symm)
  refine ⟨k,ik,jk,ok,_,_,R.cut hr u.le u.eq,⟨f,hf,rfl,u.comm⟩,g,hg,eq,?_⟩
  obtain ⟨m,e,jt⟩ := v.restrict le_rfl q.top eq
  rw [q.cut_top] at jt
  exact jt

theorem move (hp : p ∈ R.P i x y) (l : y < z) (m : z < ⊤)
    {t : Embedding M y z} (ht : Across t) (o : A) :
    ∃ j, i < j ∧ o < j ∧ ∃ a, ∃ r ∈ R.P j a z, ∃ f ∈ S.F i j,
      ∃ w : Embedding M (f.level x) a, Across w ∧
        p ≫ₘ t = f.cut (R.low hp).le rfl ≫ₘ w ≫ₘ r := by
  obtain ⟨s,v,w,rfl⟩ := ht.strict l
  obtain ⟨j,ij,oj,a,b,r,hr,f,hf,u,c⟩ := R.capture hp s (w.trans_lt m) o
  obtain ⟨g,d',e⟩ := c
  have dz := (r.target g d').symm.trans ((congrArg Arrow.dst e).trans w)
  obtain ⟨t,ht,law⟩ := slide_of_image u.le d' u.eq dz s v w ⟨g,d',e⟩
  refine ⟨j,ij,oj,_,_,R.cut hr d' dz,f,hf,t,ht,?_⟩
  exact (congrArg (fun g => g ≫ₘ left s v w) u.comm).trans (by rw [assoc,law])

end Atlas
end InfinitaryCombinatorics.MorassTwo
