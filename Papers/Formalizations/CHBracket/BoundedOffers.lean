import Formalizations.CHBracket.OfferRows
import Formalizations.CHBracket.TailSupport

/-!
# Simultaneous bounds for all refinements used by a stage

Select only the solvable requests. This set of indices need not be
internally coded since the actual choices come from a single table.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
open Cardinal
variable {κ : Cardinal.{0}}

namespace Hull
variable {M : Hull κ} {I J : Type} [OrderBot (Stage κ)] [M.Prepared] [M.Levels] [M.Basic]
  [M.Requests] [M.Arrays]
open Family Plan

theorem bounded_offers {q : I → M.Star} {g : I → Guard M.Later} {b : J → Stage κ → B κ}
    (hq : M.Represented (fun x => M.sample (q x)))
    (hg : M.Represented (fun x => M.guardAt (g x))) (h : M.Listed b) :
    ∃ D, Covered D ∧ ∀ x j a, Offers (q x) (g x) (M.H (b j)) a →
      ∃ t : M.Star, t.base = a ∧ Family.Pure (g x) (q x) t ∧ cone t ≤ M.H (b j) ∧
        Controls (M.joined t) D := by
  let S := {z : I × J × P κ // Offers (q z.1) (g z.1) (M.H (b z.2.1)) z.2.2}
  let f := fun z : S => z.val.1
  let k := fun z : S => z.val.2.1
  obtain ⟨t,u,e⟩ := offer_solutions (q := q ∘ f) (g := g ∘ f) (b := b ∘ k)
    (a := fun z : S => z.val.2.2) (hq.subst f) (hg.subst f) (h.subst k) (fun z => z.property)
  obtain ⟨D,p,c⟩ := coords_of_rows u
  refine ⟨D,p,fun x j a off => ?_⟩
  let z : S := ⟨(x,j,a),off⟩
  exact ⟨_,(e z).1,(e z).2.1,(e z).2.2,c z⟩

theorem bounded_goals (p : M.Star) {b : I → Stage κ → B κ} (h : M.Listed b)
    (dense : ∀ j, ∀ d ≤ p.base, ∃ q : M.Star, q.base ≤ d ∧ q ≤ p ∧ cone q ≤ M.H (b j)) :
    ∃ D, Covered D ∧ ∀ j, ∀ d ≤ p.base, ∃ q : M.Star, q.base ≤ d ∧
      (q ≤ p ∧ cone q ≤ M.H (b j)) ∧ Controls (M.joined q) D := by
  let g : Guard M.Later := (∅,0)
  obtain ⟨D,a,u⟩ := bounded_offers (q := fun _ : Unit => p) (g := fun _ => g)
    (M.sample_good p).repeated.rep (M.guard_good g).repeated.rep h
  refine ⟨D,a,fun j d l => ?_⟩
  obtain ⟨q,f,s,t⟩ := dense j d l
  have r : Family.Pure g p q :=
    ⟨s.base,fun x => ⟨s.tail x,fun _ _ e => (Finset.notMem_empty _ e).elim⟩⟩
  obtain ⟨w,e,y,z,k⟩ := u () j q.base ⟨q,rfl,r,t⟩
  exact ⟨w,e.le.trans f,⟨y.sub,z⟩,k⟩

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
