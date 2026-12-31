import Formalizations.CHBracket.FirstFibre
import Formalizations.CHBracket.AddRow
import Formalizations.CHBracket.Scope

/-!
# Reading a mixed ground label on every branch

The reading is continuous on the ground address space. A closed
condition forced about the label holds at every branch, and a finite
test true throughout a subcondition is forced there.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

open Plan Forcing.Boolean
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {p q : Full D}

structure ReadsSignal (p : Full D) (v : Signal (Completion (Full D))) (J : A Λ → Z) : Prop where
  cont : Continuous J
  atCell : ∀ x n, ∃ U, cone (cell p U n x) ≤ nearZ v (J x) n

namespace ReadsSignal
variable {v : Signal (Completion (Full D))} {J : A Λ → Z}

theorem inside (h : ReadsSignal p v J) {F : Set Z} (cl : IsClosed F)
    (l : cone p ≤ within v F) (x) : J x ∈ F := by
  by_contra no
  obtain ⟨n,u⟩ := Close.inside (cl.isOpen_compl.mem_nhds no)
  obtain ⟨S,k⟩ := h.atCell x n
  obtain ⟨o,e⟩ := Point.exists_point (cone_pos (cell p S n x))
  exact u _ ((nearZ_iff _ _ _ _).mp (o.mono e k))
    (within_sound cl (o.mono e ((cone_mono (cell_le p S n x)).trans l)))

theorem near (h : ReadsSignal p v J) (l : q ≤ p) (a : Z) (n)
    (e : ∀ x, Close n a (J (pull l x))) : cone q ≤ nearZ v a n := by
  refine cone_le_of_dense fun r k => ?_
  let x := pull k default
  obtain ⟨S,t⟩ := h.atCell (pull l x) n
  have sc : Scope p (pull l x) (cell p S n (pull l x)) := ⟨_,_,le_rfl⟩
  obtain ⟨T,m,z⟩ := sc.down (k.trans l) (pull_comp k l default)
  exact ⟨_,cell_le r T m default,(cone_mono z).trans (t.trans
    (solid_mono fun _ b => (e x).trans b))⟩

end ReadsSignal

theorem read_signal [OrderBot Λ] [WellFoundedLT Λ] (p : Full D)
    (v : Signal (Completion (Full D))) : ∃ q ≤ p, ∃ J, ReadsSignal q v J := by
  let R (n : ℕ) (r : Full D) := ∃ a, cone r ≤ nearZ v a n
  have dense (n r) (_ : r ≤ p) : ∃ q ≤ r, R n q := by
    obtain ⟨o,e⟩ := Point.exists_point (cone_pos r)
    let a := pointAt v o
    have nz : cone r ⊓ nearZ v a n ≠ ⊥ :=
      fun eq => o.bot (o.mono ((o.inf _ _).mpr ⟨e,(nearZ_iff _ _ _ _).mpr (.refl _ _)⟩) eq.le)
    obtain ⟨_,⟨t,rfl⟩,k⟩ := cone_dense.2 _ nz
    obtain ⟨q,l,u⟩ := Hull.refine_below (k.trans inf_le_left)
    exact ⟨q,u,a,(cone_mono l).trans (k.trans inf_le_right)⟩
  obtain ⟨q,l,S,mono,d⟩ := continuous_decisions p R
    (fun _ _ _ h ⟨a,k⟩ => ⟨a,(cone_mono h).trans k⟩) dense
  choose a ha using (show ∀ n x, ∃ u, cone (cell q (S n) n x) ≤ nearZ v u n from d)
  let J (x : A Λ) : Z := (fun k => (a (k+1) x).1 k,fun k => (a (k+1) x).2 k)
  have read (n x) (o : Point (Completion (Full D))) (e : o.holds (cone (cell q (S n) n x))) :
      Close n (J x) (pointAt v o) := by
    have ok (i : ℕ) (h : i < n) : Close (i+1) (a (i+1) x) (pointAt v o) :=
      (nearZ_iff _ _ _ _).mp (o.mono e ((cone_mono (cell_mono q x (mono h) h)).trans (ha _ _)))
    exact ⟨fun i h => (ok i h).1 i (Nat.lt_succ_self _),
      fun i h => (ok i h).2 i (Nat.lt_succ_self _)⟩
  refine ⟨q,l,J,?_,fun x n => ⟨S n,le_solid (read n x)⟩⟩
  apply continuous_iff_continuousAt.mpr
  intro x N e
  obtain ⟨n,h⟩ := Close.inside e
  obtain ⟨o,c⟩ := Point.exists_point (cone_pos (cell q (S n) n x))
  refine (cell_flat q (S n) n x).mono fun y eq => h _ ((read n x o c).trans ?_)
  exact (read n y o (by rwa [eq])).symm

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
