import Formalizations.CHBracket.Block
import Formalizations.CHBracket.ContinuousDecisions

/-!
# The piece visible at a ground address

Being below another condition on a whole finite box is stable under
taking smaller boxes and under all subsequent changes of chart.
Several such conditions have one common refinement through the point.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

open Plan
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {p q r : Full D} {x : A Λ}

def Scope (p : Full D) (x : A Λ) (q : Full D) := ∃ U n, cell p U n x ≤ q

namespace Scope

theorem of_le (l : p ≤ q) (x : A Λ) : Scope p x q :=
  ⟨∅,0,(cell_le p _ _ x).trans l⟩

theorem down (h : Scope p x q) (l : r ≤ p) {y} (e : pull l y = x) : Scope r y q := by
  subst x
  obtain ⟨U,n,k⟩ := h
  let w := full (pattern U n (pull l y))
  have near : {v | Fits U w (pull l v)} ∈ 𝓝 y :=
    ((tri_pull l).cont.tendsto _).eventually (pattern_fits U n _).near
  obtain ⟨S,m,hS⟩ := box near
  let c := cell_le r (S ∪ U) m y
  refine ⟨S ∪ U,m,le_trans ?_ k⟩
  refine (part_iff (c.trans l) (fun _ t => .inr (Finset.mem_union_right _ t))).mpr fun a => ?_
  rw [pull_comp c l]
  apply hS
  have h := fits_of_part (p := r) (S := S ∪ U) (w := full (pattern (S ∪ U) m y))
    (le_refl (cell r (S ∪ U) m y)) a
  exact fun i t => (h i (Finset.mem_union_left _ t)).trans
    (pattern_fits _ _ _ i (Finset.mem_union_left _ t)).symm

theorem near (h : Scope p x q) : ∀ᶠ z in 𝓝 x, Scope p z q := by
  obtain ⟨U,n,k⟩ := h
  exact (cell_flat p U n x).mono fun _ e => ⟨U,n,e.le.trans k⟩

theorem common (u : Scope p x q) (v : Scope p x r) :
    ∃ U n, cell p U n x ≤ q ∧ cell p U n x ≤ r := by
  obtain ⟨S,m,l⟩ := u
  obtain ⟨T,n,k⟩ := v
  exact ⟨S ∪ T,max m n,(cell_mono p x Finset.subset_union_left (le_max_left _ _)).trans l,
    (cell_mono p x Finset.subset_union_right (le_max_right _ _)).trans k⟩

theorem compatible (u : Scope p x q) (v : Scope p x r) : Compatible q r := by
  obtain ⟨U,n,e⟩ := u.common v
  exact ⟨_,e⟩

theorem range (u : Scope p x q) : ∃ y, q.f y = p.f x := by
  obtain ⟨U,n,l⟩ := u
  exact ⟨_,(apply_pull l (untag U n x)).trans (cell_center _ _ _ _)⟩

end Scope

theorem scope_three {t : Full D} (u : Scope p x q) (v : Scope p x r) (w : Scope p x t) :
    ∃ d, ∃ y, d.f y = p.f x ∧ d ≤ q ∧ d ≤ r ∧ d ≤ t := by
  obtain ⟨S,m,h,k⟩ := u.common v
  obtain ⟨U,n,j,l⟩ := Scope.common (show Scope p x (cell p S m x) from ⟨S,m,le_rfl⟩) w
  exact ⟨_,_,cell_center p U n x,j.trans h,j.trans k,l⟩

variable {T : Type} {a : Full D} {b : T → Full D}

/-- All addresses see some piece of this antichain. -/
def ReadsBlock (p : Full D) (W : Block a b) := ∀ x, ∃ t ∈ W.parts, Scope p x (b t)

namespace ReadsBlock
variable {W : Block a b} (h : ReadsBlock p W)

theorem down (l : q ≤ p) (h : ReadsBlock p W) : ReadsBlock q W := by
  intro x
  obtain ⟨t,m,u⟩ := h (pull l x)
  exact ⟨t,m,u.down l rfl⟩

def pick (x) := (h x).choose
theorem mem (x) : h.pick x ∈ W.parts := (h x).choose_spec.1
theorem sees (x) : Scope p x (b (h.pick x)) := (h x).choose_spec.2

theorem flat : Flat h.pick :=
  fun x => (h.sees x).near.mono fun y l =>
    W.unique _ (h.mem y) _ (h.mem x) ((h.sees y).compatible l)

def arg (x) := (h.sees x).range.choose
theorem output (x) : (b (h.pick x)).f (h.arg x) = p.f x := (h.sees x).range.choose_spec

theorem agrees {t : T} (m : t ∈ W.parts) (l : q ≤ p) (k : q ≤ b t) (y) :
    h.pick (pull l y) = t ∧ h.arg (pull l y) = pull k y := by
  have e := W.unique _ (h.mem (pull l y)) _ m
    (((h.sees _).down l (y := y) rfl).compatible (.of_le k y))
  refine ⟨e,(b t).chart.inj ?_⟩
  have o := h.output (pull l y)
  rwa [e,apply_pull,← apply_pull k y] at o

theorem cont : Continuous h.arg := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let t := b (h.pick x)
  apply (t.chart.cont.isClosedEmbedding t.chart.inj).isEmbedding.continuousAt_iff.mpr
  refine p.chart.cont.continuousAt.congr ?_
  filter_upwards [h.flat x] with y e
  have v := h.output y
  rw [e] at v
  exact v.symm

end ReadsBlock

theorem read_blocks [WellFoundedLT Λ] [OrderBot Λ] {I : Type} [Countable I]
    (W : I → Block a b) (l : p ≤ a) : ∃ q ≤ p, ∀ i, ReadsBlock q (W i) := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  let R (n : ℕ) (t : Full D) := ∀ i, f i = n → ∃ w ∈ (W i).parts, t ≤ b w
  have dense (n r) (k : r ≤ p) : ∃ t ≤ r, R n t := by
    by_cases e : ∃ i, f i = n
    · obtain ⟨i,rfl⟩ := e
      obtain ⟨t,u,w⟩ := (W i).cover r (k.trans l)
      exact ⟨t,u,fun j eq => by rw [hf eq]; exact w⟩
    exact ⟨r,le_rfl,fun i eq => (e ⟨i,eq⟩).elim⟩
  have down (n r t) (k : t ≤ r) (hr : R n r) : R n t := by
    intro i e
    obtain ⟨w,m,u⟩ := hr i e
    exact ⟨w,m,k.trans u⟩
  obtain ⟨q,k,U,_,r⟩ := continuous_decisions p R down dense
  refine ⟨q,k,fun i x => ?_⟩
  obtain ⟨t,m,e⟩ := r (f i) x i rfl
  exact ⟨t,m,_,_,e⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
