import InfinitaryCombinatorics.Principles.MorassTwo.Pivot

/-! # Lower factorizations across a gap in the level map

The prefix in an arrow factorization acts on the whole row at the
new source, including points outside the image of the old source.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set
universe u
variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y} {a b x r s : X}

namespace Embedding
variable (f : Embedding M a b)

def Skips (x r : X) : Prop :=
  r < f.level x ∧ ∀ u < x, f.level u < r

structure Suffix (x r : X) (d : Arrow M) : Prop where
  src : d.src = r
  dst : d.dst = f.level x
  point : ∀ p : Point M, p.level = x → ∃ t ∈ M.L d.src, d.fn t = (f.point p).val
  arrow : ∀ e : Arrow M, e.dst = x →
    ∃ t : Arrow M, ∃ l : t.dst = d.src, f.arrow e = t.thenMap d l

def HasSuffixes : Prop :=
  ∀ x ≤ a, ∀ r, f.Skips x r → ∃ d, f.Suffix x r d

variable {f} {d : Arrow M}

theorem Suffix.refine_to (h : f.Suffix x r d) (rs : r < s) (sy : s < f.level x) :
    ∃ t, f.Suffix x s t := by
  obtain ⟨p,t,_,_,u,_,w,rfl⟩ := d.factor (h.src.trans_lt rs) (sy.trans_eq h.dst.symm)
  refine ⟨t,u,h.dst,?_,?_⟩
  · intro q eq
    obtain ⟨z,m,l⟩ := h.point q eq
    exact ⟨p.fn z,w ▸ p.maps m, (p.thenMap_apply t w m).symm.trans l⟩
  intro e eq
  obtain ⟨g,l,z⟩ := h.arrow e eq
  exact ⟨g.thenMap p l,w,z.trans (g.assoc p t l w).symm⟩

theorem Suffix.pair (h : f.Suffix x r d) {e g : Arrow M}
    (u : e.dst = x) (v : g.dst = x) :
    ∃ p q : Arrow M, ∃ a : p.dst = d.src, ∃ b : q.dst = d.src,
      f.arrow e = p.thenMap d a ∧ f.arrow g = q.thenMap d b := by
  obtain ⟨p,a,w⟩ := h.arrow e u
  obtain ⟨q,b,t⟩ := h.arrow g v
  exact ⟨p,q,a,b,w,t⟩

end Embedding

def Stages.HasSuffixes (S : Stages M A) : Prop :=
  ∀ ⦃i j⦄, i < j → ∀ f ∈ S.F i j, f.HasSuffixes

end InfinitaryCombinatorics.MorassTwo
