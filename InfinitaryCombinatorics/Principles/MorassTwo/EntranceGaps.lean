import InfinitaryCombinatorics.Principles.MorassTwo.Pivot

/-! # Gaps and incoming arrows at an upper pivot

A gap before x is witnessed by one value strictly above all
images of earlier inputs and strictly below the image of x.
This also detects a jump at the bottom of the row.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set
universe u
variable {X Y : Type u} [LinearOrder X] [LinearOrder Y]
variable {M : MorassDiagram X Y} {a b c : X} {e : Arrow M}

def Arrow.gaps (e : Arrow M) : Set Y :=
  {x ∈ M.L e.src | ∃ y ∈ M.L e.dst, y < e.fn x ∧
    ∀ z ∈ M.L e.src, z < x → e.fn z < y}

namespace Embedding

/-- The pivot determines the entire action on arrows ending at its
source, including inputs outside any smaller embedded subdiagram. -/
theorem Pivot.incoming {f : Embedding M a b} (p : f.Pivot e)
    (r : Arrow M) (h : r.dst = e.src) : f.arrow r = r.thenMap e h := by
  have le := h.trans_le p.source
  have lt := r.lt.trans_eq h
  refine Arrow.ext ((f.source _ le).trans (p.fixed.level _ lt))
    ((f.target _ le).trans ((congrArg f.level h).trans p.target.symm)) ?_
  intro x hx
  have m : x ∈ M.L r.src := (f.source _ le).trans (p.fixed.level _ lt) ▸ hx
  let v : Point M := ⟨r.src,x,m⟩
  let w : Point M := r.act v rfl
  have im := f.natural _ _ _ le (r.takes_act v rfl)
  rw [p.fixed.point v lt] at im
  rw [Arrow.thenMap_apply _ _ h m]
  exact im.2.2.trans (p.first w h).2.2.symm

theorem Pivot.prepend {f : Embedding M a b} {g : Embedding M b c}
    (p : g.Pivot e) (lt : e.src < a) (fix : f.FixedBelow a) :
    (f.thenMap g).Pivot e := by
  refine ⟨lt.le,?_,⟨?_,?_,?_⟩,?_⟩
  · rw [then_level _ _ lt.le,fix.level _ lt,p.target]
  · intro i hi
    rw [then_level _ _ (hi.trans lt).le,fix.level _ (hi.trans lt),p.fixed.level _ hi]
  · intro v hv
    rw [then_point _ _ (hv.trans lt).le,fix.point _ (hv.trans lt),p.fixed.point _ hv]
  · intro d hd
    rw [then_arrow _ _ (hd.trans lt).le,fix.arrow _ (hd.trans lt),p.fixed.arrow _ hd]
  intro v hv
  have va := hv.trans_lt lt
  rw [then_point _ _ va.le,fix.point _ va]
  exact p.first _ hv

end Embedding
end InfinitaryCombinatorics.MorassTwo
