import Formalizations.CHBracket.Segments

/-!
# Boolean information on a neighbourhood of an address

A statement holds locally if a finite address cell forces it. This
relation is closed under finite meets. No countable completeness or
ultrafilter property is assumed at an individual address.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}
  {H : Type} [Preorder H] {Y : Type}
open Plan

namespace Segment
variable (G : Segment D s H) {p q r : H} {x y : A Λ} {b c : Completion H}

def back (l : q ≤ p) (x : A Λ) := pull (G.mono l) x

theorem back_cont (l : q ≤ p) : Continuous (G.back l) := (tri_pull (G.mono l)).cont

theorem back_trans (u : r ≤ q) (v : q ≤ p) (x) :
    G.back (u.trans v) x = G.back v (G.back u x) :=
  pull_comp (G.mono u) (G.mono v) x

theorem back_id (h : p ≤ p) (x) : G.back h x = x := pull_id _ _

def At (p : H) (x : A Λ) (b : Completion H) :=
  ∃ U n, cone (G.take (cell (G.lift p) U n x)) ≤ b

theorem on_cell (p : H) (U : Finset Λ) (n) (x) : G.take (cell (G.lift p) U n x) ≤ p :=
  (G.proj.mono (cell_le _ _ _ _)).trans_eq (G.section_id _)

theorem at_of_le (h : cone p ≤ b) (x : A Λ) : G.At p x b :=
  ⟨∅,0,(cone_mono (G.on_cell p _ _ _)).trans h⟩

variable {G}

theorem At.mono (h : G.At p x b) (e : b ≤ c) : G.At p x c := by
  obtain ⟨U,n,l⟩ := h
  exact ⟨U,n,l.trans e⟩

theorem At.near (h : G.At p x b) : ∀ᶠ y in 𝓝 x, G.At p y b := by
  obtain ⟨U,n,l⟩ := h
  exact (cell_flat (G.lift p) U n x).mono fun y e => ⟨U,n,by rw [e]; exact l⟩

theorem At.earlier (h : G.At p x b) (e : SameBelow s x y) : G.At p y b := by
  obtain ⟨U,n,l⟩ := h
  rw [G.faces _ _ _ _ _ e,G.section_id] at l
  exact ⟨U,n,l⟩

theorem At.meet (h : G.At p x b) (e : G.At p x c) : G.At p x (b ⊓ c) := by
  obtain ⟨U,n,l⟩ := h
  obtain ⟨V,m,k⟩ := e
  refine ⟨U ∪ V,max n m,le_inf ?_ ?_⟩
  · exact (cone_mono (G.proj.mono (cell_mono _ _ Finset.subset_union_left (le_max_left _ _)))).trans l
  · exact (cone_mono (G.proj.mono (cell_mono _ _ Finset.subset_union_right (le_max_right _ _)))).trans k

theorem At.pos (h : G.At p x b) : b ≠ ⊥ := by
  obtain ⟨_,_,e⟩ := h
  exact fun l => cone_pos _ (bot_unique (e.trans_eq l))

theorem At.ne (h : G.At p x b) (e : G.At p x bᶜ) : False :=
  (h.meet e).pos (inf_compl_eq_bot)

theorem At.down {l : q ≤ p} (h : G.At p (G.back l y) b) : G.At q y b := by
  obtain ⟨U,n,k⟩ := h
  have sc : Scope (G.lift p) (G.back l y) (cell (G.lift p) U n (G.back l y)) :=
    ⟨U,n,le_rfl⟩
  obtain ⟨V,m,e⟩ := sc.down (G.mono l) (y := y) rfl
  exact ⟨V,m,(cone_mono (G.proj.mono e)).trans k⟩

variable (G)

theorem everywhere (p : H) (b : Completion H) : cone p ≤ b ↔ ∀ x, G.At p x b := by
  refine ⟨G.at_of_le,fun h => ?_⟩
  rw [← G.section_id p,← G.proj.cone_embed]
  refine cone_le_of_dense fun r l => ?_
  let x := pull l default
  obtain ⟨U,n,k⟩ := h x
  have sc : Scope (G.lift p) x (cell (G.lift p) U n x) := ⟨U,n,le_rfl⟩
  obtain ⟨V,m,e⟩ := sc.down l (y := default) rfl
  exact ⟨_,cell_le r V m default,(cone_mono e).trans (G.proj.cone_embed.mpr k)⟩

end Segment

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
