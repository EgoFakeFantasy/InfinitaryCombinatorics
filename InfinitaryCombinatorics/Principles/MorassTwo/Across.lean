import InfinitaryCombinatorics.Principles.MorassTwo.Cut

/-! # Moving the endpoint along a lower arrow

Allowing the empty move makes factorization through either endpoint
literal. Naturality on points and horizontal composition give the
commuting square with every initial restriction of an embedding.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set Cardinal
universe u

variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y} {a b c d x y z : X}

namespace Embedding

inductive Across : {a b : X} → Embedding M a b → Prop
  | refl (a : X) : Across (Embedding.refl M a)
  | step (t : Arrow M) {a b : X} (s : t.src = a) (d : t.dst = b) : Across (left t s d)

theorem left_left (p q : Arrow M) (s : p.src = a) (d : p.dst = b) (r : q.src = b)
    (u : q.dst = c) :
    left p s d ≫ₘ left q r u = left (p.thenMap q (d.trans r.symm)) s u := by
  have ab : a < b := s ▸ d ▸ p.lt
  have f := left_fixed p s d
  have g := left_fixed q r u
  apply eq_left
  · constructor
    · intro i h
      rw [then_level _ _ h.le,f.level _ h,g.level _ (h.trans ab)]
    · intro i h
      rw [then_point _ _ h.le,f.point _ h,g.point _ (h.trans ab)]
    intro i h
    rw [then_arrow _ _ h.le,f.arrow _ h,g.arrow _ (h.trans ab)]
  intro x m
  rw [then_point _ _ m.le,left_point _ _ _ m,left_point _ _ _
    (show (p.act x (m.trans s.symm)).level = b from d)]
  exact (p.takes_act _ _).trans (q.takes_act _ _) _

namespace Across
variable {p : Embedding M a b} {q : Embedding M b c}

theorem le (h : Across p) : a ≤ b := by
  cases h with
  | refl => exact le_rfl
  | step t s d => exact (s ▸ d ▸ t.lt : a < b).le

theorem strict (h : Across p) (l : a < b) :
    ∃ t : Arrow M, ∃ s : t.src = a, ∃ d : t.dst = b, p = left t s d := by
  cases h with
  | refl => exact (lt_irrefl _ l).elim
  | step t s d => exact ⟨t,s,d,rfl⟩

theorem comp (h : Across p) (m : Across q) : Across (p ≫ₘ q) := by
  cases h with
  | refl => rwa [refl_then]
  | step t s d =>
    cases m with
    | refl => rw [then_refl]; exact .step t s d
    | step r w z => rw [left_left]; exact .step _ _ _

theorem factor (h : Across p) (l : a ≤ x) (m : x ≤ b) :
    ∃ r : Embedding M a x, ∃ s : Embedding M x b, Across r ∧ Across s ∧ p = r ≫ₘ s := by
  rcases l.eq_or_lt with rfl|l
  · exact ⟨_,p,.refl _,h,(p.refl_then).symm⟩
  rcases m.eq_or_lt with rfl|m
  · exact ⟨p,_,h,.refl _,(p.then_refl).symm⟩
  obtain ⟨t,u,v,rfl⟩ := h.strict (l.trans m)
  obtain ⟨g,k,s,d,s',d',_,rfl⟩ := t.factor (u.trans_lt l) (m.trans_eq v.symm)
  exact ⟨_,_,.step g u d,.step k s' v,(left_left g k u d s' v).symm⟩

end Across

theorem slide (f : Embedding M a b) (t : Arrow M) (s : t.src = x) (d : t.dst = y)
    (l : x ≤ a) (m : y ≤ a) (e : f.level x = c) (v : f.level y = z) :
    left t s d ≫ₘ f.cut m v = f.cut l e ≫ₘ left (f.arrow t)
      ((f.source t (d.trans_le m)).trans ((congrArg f.level s).trans e))
      ((f.target t (d.trans_le m)).trans ((congrArg f.level d).trans v)) := by
  have xy : x < y := s ▸ d ▸ t.lt
  have f₀ := left_fixed t s d
  have f₁ := left_fixed (f.arrow t)
    ((f.source t (d.trans_le m)).trans ((congrArg f.level s).trans e))
    ((f.target t (d.trans_le m)).trans ((congrArg f.level d).trans v))
  have low {i : X} (h : i < x) : f.level i < c :=
    (f.strict (h.le.trans l) l h).trans_eq e
  apply ext
  · intro i h
    rcases (show i ≤ x from h).eq_or_lt with rfl|r
    · exact top _ |>.trans (top _).symm
    rw [then_level _ _ h,then_level _ _ h,f₀.level _ r,
      cut_level _ _ _ (r.trans xy).le,cut_level _ _ _ h,f₁.level _ (low r)]
  · intro i h
    rw [then_point _ _ h,then_point _ _ h,cut_point _ _ _ h]
    rcases h.eq_or_lt with r|r
    · rw [left_point _ _ _ r,cut_point _ _ _ (show (t.act i (r.trans s.symm)).level ≤ y from d.le),
        left_point _ _ _ ((f.point_level _ (r.trans_le l)).trans ((congrArg f.level r).trans e))]
      exact (f.natural t i _ (d.trans_le m) (t.takes_act _ _)).unique ((f.arrow t).takes_act _ _)
    rw [f₀.point _ r,cut_point _ _ _ (r.trans xy).le,
      f₁.point _ ((f.point_level _ (r.le.trans l)).trans_lt (low r))]
  intro i h
  rw [then_arrow _ _ h,then_arrow _ _ h,cut_arrow _ _ _ h]
  rcases h.eq_or_lt with r|r
  · rw [left_arrow _ _ _ r,cut_arrow _ _ _
      (show (i.thenMap t (r.trans s.symm)).dst ≤ y from d.le),
      left_arrow _ _ _ ((f.target _ (r.trans_le l)).trans ((congrArg f.level r).trans e))]
    exact (f.horizontal i t (r.trans s.symm) (d.trans_le m)).choose_spec
  rw [f₀.arrow _ r,cut_arrow _ _ _ (r.trans xy).le,
    f₁.arrow _ ((f.target _ (r.le.trans l)).trans_lt (low r))]

theorem Across.carry {p : Embedding M x y} (h : Across p) (f : Embedding M a b)
    (l : x ≤ a) (m : y ≤ a) (e : f.level x = c) (v : f.level y = z) :
    ∃ q : Embedding M c z, Across q ∧ p ≫ₘ f.cut m v = f.cut l e ≫ₘ q := by
  cases h with
  | refl =>
    obtain rfl := e.symm.trans v
    refine ⟨_,.refl _,?_⟩
    rw [refl_then,then_refl]
  | step t s d => exact ⟨_,.step _ _ _,f.slide t s d l m e v⟩

end Embedding
end InfinitaryCombinatorics.MorassTwo
