import Formalizations.CHBracket.SeedMeasure
import Formalizations.CHBracket.HolySchlicht

/-!
# The embedding formulation of ω₁-Ramseyness

Use Definition 5.1 of Holy and Schlicht with a transitive target.
The source is a possibly nontransitive elementary submodel of H(θ).
We compose the given embedding with the inverse collapse, preserving
the critical point and the subsets of κ on both sides.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

structure Part.Embedding {V : World} (M : Part V) (κ : Cardinal.{0}) where
  N : World
  j : Z → Z
  maps : ∀ {a}, a ∈ M.X → j a ∈ N.U
  transfer : ∀ {n : ℕ} (φ : Formula 1 n) (ρ : Env M.model n),
    Formula.satisfies ρ φ ↔ Formula.satisfies (ℳ := N.M)
      ⟨fun i => ⟨j (ρ.bound i).val,maps (ρ.bound i).property⟩,
       fun i => ⟨j (ρ.free i).val,maps (ρ.free i).property⟩⟩ φ
  fixed : ∀ i : Stage κ, j (idx i) = idx i
  moves : K κ ∈ j (K κ)
  preserves : ∀ x : Z, x ⊆ K κ → (x ∈ M.X ↔ x ∈ N.U)

namespace Part.Embedding
variable {V : World} {M : Part V} (J : M.Embedding κ)

def elementary : Elementary M.W J.N where
  j := J.j ∘ M.inv
  maps h := J.maps (M.inv_mem h)
  transfer φ ρ := by
    refine (M.iso.holds φ ρ).trans ((J.transfer φ (M.iso.transport ρ)).trans ?_)
    apply iff_of_eq
    apply congrArg (fun η : Env J.N.M _ => Formula.satisfies η φ)
    apply congrArg₂ (@Env.mk J.N.M _)
    · exact funext fun i => Subtype.ext (congrArg J.j (M.inv_at (ρ.bound i)).symm)
    exact funext fun i => Subtype.ext (congrArg J.j (M.inv_at (ρ.free i)).symm)

def seed (s : M.Indexed κ) : CriticalSeed M.W κ where
  base := s.contains
  V := J.N
  e := J.elementary
  fixed i := (congrArg J.j (s.image_index i)).trans (J.fixed i)
  moves := by
    change K κ ∈ J.j (M.inv (K κ))
    rw [s.imageK]
    exact J.moves
  preserves x p := (Iff.intro (s.original p) (fun a => M.internal a (s.fixedK p))).trans
    (J.preserves x p)

end Part.Embedding

def OmegaOneRamsey (κ : Cardinal.{0}) : Prop :=
  AtHosts κ fun M => Nonempty (M.Embedding κ)

namespace OmegaOneRamsey
variable (h : OmegaOneRamsey κ)
include h

theorem measures : SubsetMeasures κ :=
  AtHosts.measures h fun _ s d => d.map fun J => (J.seed s).measure

theorem inaccessible : κ.IsInaccessible := h.measures.inaccessible

theorem hasHulls : HasHulls κ := h.measures.hasHulls

end OmegaOneRamsey

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
