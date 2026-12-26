import Formalizations.CHBracket.JointRead
import Formalizations.CHBracket.Reading

/-!
# Reading countably many dense requirements at every address

The faces containing a fixed address form a decreasing sequence.
A closed statement about the output can therefore be recovered from
arbitrarily fine possibilities on these faces.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

open Plan
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {p q : Full D} {U T : Finset Λ} {m n : ℕ}

def cell (p : Full D) (U : Finset Λ) (n : ℕ) (x : A Λ) :=
  Plan.face U (pattern U n x) p

theorem cell_le (p : Full D) (U : Finset Λ) (n) (x) : cell p U n x ≤ p := p.part_le _ _

theorem cell_center (p : Full D) (U : Finset Λ) (n) (x) :
    (cell p U n x).f (untag U n x) = p.f x :=
  congrArg p.f (pattern_fits U n x).inverse

theorem cell_mono (p : Full D) (x : A Λ) (u : U ⊆ T) (h : m ≤ n) :
    cell p T n x ≤ cell p U m x := by
  refine (Plan.part_iff (cell_le p T n x) (fun _ e => .inr (u e))).mpr fun y i hi => ?_
  have e := Plan.fits_of_part (p := p) (S := T) (w := full (pattern T n x))
    (le_refl (cell p T n x)) y i (u hi)
  rw [← pattern_fits T n x i (u hi)] at e
  rw [← pattern_fits U m x i hi]
  exact ((Agree.of_clip e).shorten h).clip_eq

theorem cell_flat (p : Full D) (U : Finset Λ) (n) : Flat (cell p U n) :=
  fun x => (pattern_flat U n x).mono fun _ e => congrArg (fun a => Plan.face U a p) e

theorem cell_inside {x : A Λ} {N : Set (A Λ)} (h : N ∈ 𝓝 (p.f x)) :
    ∃ q ≤ p, ∀ y, q.f y ∈ N := by
  obtain ⟨U,n,u⟩ := box (p.chart.cont.continuousAt.preimage_mem_nhds h)
  exact ⟨_,p.part_le U (fun i => clip n (x i)),fun y => u _ (tag_fits U _ y)⟩

variable [OrderBot Λ] [WellFoundedLT Λ]

theorem continuous_decisions (p : Full D) (R : ℕ → Full D → Prop)
    (down : ∀ n q r, r ≤ q → R n q → R n r)
    (dense : ∀ n q, q ≤ p → ∃ r ≤ q, R n r) :
    ∃ q ≤ p, ∃ U : ℕ → Finset Λ, Monotone U ∧ ∀ n x, R n (cell q (U n) n x) := by
  let L (n : ℕ) (q : Full D) := R n q ∨ ¬ Compatible q p
  have lower (n q r) (l : r ≤ q) (h : L n q) : L n r :=
    h.imp (down _ _ _ l) (fun f ⟨s,u,v⟩ => f ⟨s,u.trans l,v⟩)
  have all (n q) : ∃ r ≤ q, L n r := by
    by_cases k : Compatible q p
    · obtain ⟨s,sq,sp⟩ := k
      obtain ⟨r,l,h⟩ := dense n s sp
      exact ⟨r,l.trans sq,.inl h⟩
    exact ⟨_,le_rfl,.inr k⟩
  let goal (g : Guard Λ) (q : Full D) := ∀ a : Assignment g.1 g.2, L g.2 (Plan.face g.1 a q)
  obtain ⟨q,l,U,mono,t⟩ := Plan.omega_fusion p ∅ goal
    (fun _ _ _ k e a => lower _ _ _ (k.keep _) (e a))
    (fun g q => (fronts D).decide g q (L g.2) (lower _) (fun r _ => all _ r))
  refine ⟨q,l,U,mono,fun n x => ?_⟩
  exact ((t n).2.2 (pattern _ n x)).resolve_right
    (fun e => e ⟨_,le_rfl,(cell_le q (U n) n x).trans l⟩)

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
