import Formalizations.CHBracket.CellTruth
import Formalizations.CHBracket.Decide

/-!
# Clopen tests on the address space of a condition

Only a test determined below the current cut is encoded. Its value
in the completion is characterized on every branch, and the same
characterization holds after changing to stronger coordinates.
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

def enc (p : H) (E : A Λ → Prop) : Completion H :=
  certified fun q => ∃ l : q ≤ p, ∀ x, E (G.back l x)

theorem enc_le (p : H) (E : A Λ → Prop) : G.enc p E ≤ cone p := by
  unfold enc certified
  exact iSup_le fun _ => iSup_le fun h => cone_mono h.choose

theorem enc_anti {E F : A Λ → Prop} (p : H) (k : ∀ x, E x → F x → False) :
    G.enc p E ⊓ G.enc p F = ⊥ := by
  refine certified_anti ?_
  rintro q r ⟨l,e⟩ ⟨m,f⟩ ⟨a,aq,ar⟩
  have u := e (G.back aq default)
  have v := f (G.back ar default)
  rw [← G.back_trans] at u v
  exact k _ u v

theorem enc_negative (p : H) (E : A Λ → Prop) :
    G.enc p (fun x => ¬ E x) ≤ (G.enc p E)ᶜ :=
  le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (G.enc_anti p (fun _ u v => u v)))

theorem cell_back (p : H) (U : Finset Λ) (n : ℕ) (x z : A Λ) :
    SameBelow s (G.back (G.on_cell p U n x) z) (tag U (full (pattern U n x)) z) := by
  intro i hi
  refine ((G.lift p).chart.atCut (i := i)).mp ?_ i le_rfl
  unfold back
  rw [apply_pull]
  exact (G.earlier _ _).same hi

theorem enc_at {E : A Λ → Prop} (early : EarlyAt s E) (nhood : ∀ᶠ z in 𝓝 x, E z)
    (p : H) : G.At p x (G.enc p E) := by
  obtain ⟨U,n,h⟩ := box (B := {z | E z}) nhood
  refine ⟨U,n,certify (D := fun q => ∃ l : q ≤ p, ∀ y, E (G.back l y))
    ⟨G.on_cell _ _ _ _,fun z => ?_⟩⟩
  rw [early _ _ (G.cell_back p U n x z)]
  exact h _ fun i hi => (tag_fits _ _ _ _ hi).trans (pattern_fits U n x i hi).symm

theorem enc_true {E : A Λ → Prop} (early : EarlyAt s E) (flat : Flat E)
    (p : H) (h : E x) : G.At p x (G.enc p E) :=
  G.enc_at early ((flat x).mono fun _ e => e.symm ▸ h) p

theorem enc_false {E : A Λ → Prop} (early : EarlyAt s E) (flat : Flat E)
    (p : H) (h : ¬ E x) : G.At p x (G.enc p E)ᶜ :=
  (G.enc_at (E := fun y => ¬ E y) (fun z w e => congrArg Not (early z w e))
    ((flat x).mono fun _ e => mt (Eq.mp e) h) p).mono (G.enc_negative _ _)

theorem enc_iff {E : A Λ → Prop} (early : EarlyAt s E) (flat : Flat E)
    (p : H) (x : A Λ) : G.At p x (G.enc p E) ↔ E x :=
  ⟨fun u => by_contra fun e => u.ne (G.enc_false early flat p e),G.enc_true early flat p⟩

theorem enc_restrict (l : q ≤ p) {E : A Λ → Prop} (early : EarlyAt s E) (flat : Flat E)
    (x : A Λ) : G.At q x (G.enc p E) ↔ E (G.back l x) :=
  ⟨fun u => by_contra fun e => u.ne ((G.enc_false early flat p e).down (l := l)),
    fun e => (G.enc_true early flat p e).down (l := l)⟩

theorem enc_bound {E : A Λ → Prop} {b : Completion H}
    (h : ∀ z, E z → G.At p z b) : G.enc p E ≤ b := by
  unfold enc certified
  refine iSup_le fun q => iSup_le ?_
  rintro ⟨l,u⟩
  exact (G.everywhere q b).mpr fun x => (h _ (u x)).down (l := l)

end Segment

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
