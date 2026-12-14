import InfinitaryCombinatorics.Forcing.EDAccum
import InfinitaryCombinatorics.Forcing.LinkedSupport

/-! Fréchet-Knaster for the finite support ED iteration. Keep both
the stems and the number of promises constant on the Δ-system root.
No restriction is placed on the names of the promises. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

namespace Presentation
variable {I : Type} [LinearOrder I] (C : Presentation I (· ≠ ·))

theorem frechetKnaster {κ : Cardinal} (reg : κ.IsRegular) (unc : ℵ₀ < κ) :
    FrechetKnaster κ C.Poset := by
  classical
  intro U size
  obtain ⟨T,sub,s,sz,_,delta⟩ := regular_delta_system reg unc size
    (fun p : C.Poset => support (raw p))
  let pattern (p : C.Poset) (i : s) :=
    (((raw p).atCoord i.val).1,((raw p).atCoord i.val).2.card)
  have small : #(s → Stem.Prefix × ℕ) < κ :=
    (mk_le_aleph0_iff.mpr inferInstance).trans_lt unc
  obtain ⟨V,vs,card,g,eq⟩ := regular_fiber reg sz pattern small
  refine ⟨V,vs.trans sub,card,fun p hp => ?_⟩
  by_cases repeatHit : ∃ q, ∀ k : ℕ, ∃ n ≥ k, p n = q
  · obtain ⟨q,hq⟩ := repeatHit
    refine ⟨q,fun r l k => ?_⟩
    obtain ⟨n,kn,e⟩ := hq k
    exact ⟨n,kn,r,le_rfl,l.trans_eq e.symm⟩
  push Not at repeatHit
  have same (i : I) (hi : i ∈ s) (n : ℕ) :=
    Prod.mk.inj (show pattern (p n) ⟨i,hi⟩ = pattern (p 0) ⟨i,hi⟩ from
      congrFun ((eq _ (hp n)).trans (eq _ (hp 0)).symm) _)
  have rare (j : I) (_ : j ∈ (univ : Set I)) (out : j ∉ s) :
      ∃ k, ∀ n ≥ k, (raw (p n)).atCoord j = blank := by
    by_cases ex : ∃ n, (raw (p n)).atCoord j ≠ blank
    · obtain ⟨m,hm⟩ := ex
      obtain ⟨k,hk⟩ := repeatHit (p m)
      refine ⟨k,fun n kn => ?_⟩
      by_contra nz
      apply out
      change j ∈ (s : Set I)
      rw [← delta (vs (hp n)) (vs (hp m)) (hk n kn)]
      exact ⟨mem_support.mpr nz,mem_support.mpr hm⟩
    exact ⟨0,fun n _ => not_not.mp fun e => ex ⟨n,e⟩⟩
  obtain ⟨q,hq⟩ := C.accum isLowerSet_univ s (subset_univ _) (fun n => raw (p n)) same rare
  refine ⟨cond C.finalOrder q,fun r l k => ?_⟩
  obtain ⟨n,kn,t,tr,tp⟩ := hq (raw r) (C.ext.mp l) k
  exact ⟨n,kn,cond C.finalOrder t,C.ext.mpr tr,C.ext.mpr tp⟩

end Presentation

end InfinitaryCombinatorics.Forcing.StemIteration
