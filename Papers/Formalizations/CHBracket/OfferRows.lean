import Formalizations.CHBracket.GuardRows
import Formalizations.CHBracket.OfferTable

/-!
# Uniform choice of continuations

Use representatives modulo the filter for inputs of the inner lift.
Solvability is tested before choosing a representative of a witness.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
open Cardinal
variable {κ : Cardinal.{0}}

namespace Hull
variable {M : Hull κ} {I : Type} [OrderBot (Stage κ)] [M.Prepared] [M.Levels] [M.Basic]
  [M.Requests]
variable {q : I → M.Star} {g : I → Guard M.Later} {b : I → Stage κ → B κ}
  {a : I → P κ}

omit [M.Basic] in
theorem request_rows (hq : M.Represented (fun x => M.sample (q x)))
    (hg : M.Represented (fun x => M.guardAt (g x))) (h : M.Listed b) :
    M.Represented (fun x j => M.requestAt (q x) (g x) j (a x) (b x j)) := by
  have l := (M.level_good ⊥).repeated.rep.map₂ (g := Prod.mk) hg (Requests.pairL (M := M))
  have u := hq.map₂ (g := Prod.mk) (Levels.enumP.constants a).rep (Requests.pairP (M := M))
  have v := u.map₂ (g := Prod.mk) h.rep (Requests.pairB (M := M))
  exact l.map₂ (g := Prod.mk) v (Requests.pairR (M := M))

theorem offer_solutions (hq : M.Represented (fun x => M.sample (q x)))
    (hg : M.Represented (fun x => M.guardAt (g x))) (h : M.Listed b)
    (off : ∀ x, Offers (q x) (g x) (M.H (b x)) (a x)) :
    ∃ t : I → M.Star, M.Represented (fun x => M.sample (t x)) ∧
      ∀ x, (t x).base = a x ∧ Family.Pure (g x) (q x) (t x) ∧ cone (t x) ≤ M.H (b x) := by
  obtain ⟨v,s,e⟩ := request_rows (a := a) hq hg h
  have good := s.map (g := solution) (Requests.sol (M := M))
  choose t ht using fun x => M.every _ (good.good x)
  refine ⟨t,⟨_,good,fun x => (ht x).symm⟩,fun x => ?_⟩
  have valid : ∀ᶠ j in M.U, Solves (M.requestAt (q x) (g x) j (a x) (b x j)) (M.sample (t x) j) := by
    have possible := (offers_iff (q x) (g x) (h.good x) _).mp (off x)
    filter_upwards [ht x,e x,possible] with j r w k
    rw [r,w]
    exact solves _ k
  obtain ⟨j,w,c⟩ := (valid.and (M.sample_base (t x))).exists
  exact ⟨c.symm.trans w.1,(M.sample_pure _ _ _).mpr (valid.mono fun _ z => z.2.1),
    M.write (valid.mono fun _ z => z.2.2)⟩

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
