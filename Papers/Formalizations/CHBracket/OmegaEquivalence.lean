import Formalizations.CHBracket.PowerTrace

/-!
# The embedding and filter formulations at ω₁

A filter on the original elementary submodel gives an internally
normal measure on its transitive collapse. The restricted ultrapower
built from that measure gives the embedding. Composition with the
collapse returns an embedding on the same original source.

Together with ReturnFilter this proves the equivalence for the two
formulations used here, including the common host at each height.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace Part
variable {V : World} {M : Part V}

def lower (M : Part V) {n : ℕ} (ρ : Env M.model n) : Env M.W.M n :=
  ⟨M.bijection ∘ ρ.bound,M.bijection ∘ ρ.free⟩

theorem lower_iff (M : Part V) {n : ℕ} (φ : Formula 1 n) (ρ : Env M.model n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (M.lower ρ) φ := by
  have u := (M.iso.holds φ (M.lower ρ)).symm
  have eq : M.iso.transport (M.lower ρ) = ρ := by
    apply congrArg₂ (@Env.mk M.model _)
    · exact funext fun i => M.bijection.symm_apply_apply (ρ.bound i)
    exact funext fun i => M.bijection.symm_apply_apply (ρ.free i)
  rwa [eq] at u

def Indexed.fromSeed (s : M.Indexed κ) (C : CriticalSeed M.W κ) : M.Embedding κ where
  N := C.V
  j := C.e.j ∘ M.col
  maps a := C.e.maps (M.hit a)
  transfer φ ρ := (M.lower_iff φ ρ).trans (C.e.transfer φ (M.lower ρ))
  fixed i := (congrArg C.e.j (s.index i)).trans (C.fixed i)
  moves := by
    change K κ ∈ C.e.j (M.col (K κ))
    rw [s.fixedK Subset.rfl]
    exact C.moves
  preserves x a := (Iff.intro (fun h => M.internal h (s.fixedK a)) (s.original a)).trans
    (C.preserves x a)

end Part

theorem OmegaOneRamseyFilter.embedding (h : OmegaOneRamseyFilter κ) : OmegaOneRamsey κ := by
  refine ⟨h.1,fun ρ => ?_⟩
  obtain ⟨θ,t,r,V,l,g⟩ := h.2 (max ρ κ)
  have lt := (le_max_right ρ κ).trans_lt t
  refine ⟨θ,(le_max_left _ _).trans_lt t,r,V,l,fun A a => ?_⟩
  obtain ⟨M,b,s,p,c,d,_⟩ := g A a
  let S : InternalPower.Source κ :=
    ⟨h.1,M.W,s.contains,M.uncollapse.orders (l.orders (h.1.trans lt)),
      s.omegaClosed h.1 c,d.measure s h.1,d.induced_normal s h.1⟩
  exact ⟨M,b,s,p,c,⟨s.fromSeed S.seed⟩⟩

theorem omegaOne_iff_filter : OmegaOneRamsey κ ↔ OmegaOneRamseyFilter κ :=
  ⟨OmegaOneRamsey.filter,OmegaOneRamseyFilter.embedding⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
