import Formalizations.CHBracket.SourceModel
import Formalizations.CHBracket.TargetModel

/-!
# Elementarity of the constant representatives

The two Łoś statements are evaluated on the same list of parameters
at a single index, so this applies to all first-order formulas.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection
variable {κ : Cardinal.{0}} {m : MeasureAt κ} {n : ℕ}
namespace Samples
variable (S : Samples m)

def const (a : S.src) : S.tgt := ⟨_,S.constantStreams _ a.property⟩

def j (x : Z) : Z :=
  if h : x ∈ S.source.U then S.collapse (S.const (S.src_mem.mp h).choose) else ∅

theorem j_val (a : S.src) : S.j a.val.val = S.collapse (S.const a) := by
  have h := S.src_hit a.property
  have e : (S.src_mem.mp h).choose = a :=
    Subtype.ext (Subtype.ext (S.src_mem.mp h).choose_spec)
  rw [j,dite_eq_left h,e]

theorem maps {x : Z} (h : x ∈ S.source.U) : S.j x ∈ S.target.U := by
  obtain ⟨a,rfl⟩ := S.src_mem.mp h
  rw [S.j_val]
  exact S.target.hit (S.const a)

theorem compare (φ : Formula 1 n) (b : Fin n → S.src) (f : ℕ → S.src) :
    Formula.satisfies (ℳ := S.source.world.M) ⟨S.source.out ∘ b,S.source.out ∘ f⟩ φ ↔
    Formula.satisfies (ℳ := S.target.world.M)
      ⟨S.target.out ∘ S.const ∘ b,S.target.out ∘ S.const ∘ f⟩ φ := by
  obtain ⟨_,u,v⟩ := ((S.source.satisfy φ b f).and
    (S.target.satisfy φ (S.const ∘ b) (S.const ∘ f))).exists
  exact u.trans v.symm

theorem translated {I : Type} (f : I → S.src) :
    (fun i => (⟨S.j (S.source.out (f i)).val,S.maps (S.source.out (f i)).property⟩ :
      ↥S.target.U)) = S.target.out ∘ S.const ∘ f :=
  funext fun i => Subtype.ext (S.j_val (f i))

def embedding : Elementary S.source.world S.target.world where
  j := S.j
  maps := S.maps
  transfer φ ρ := by
    choose b hb using fun i => S.source.onto (ρ.bound i)
    choose f hf using fun i => S.source.onto (ρ.free i)
    have e : ρ = (⟨S.source.out ∘ b,S.source.out ∘ f⟩ : Env S.source.world.M _) :=
      (congrArg₂ (@Env.mk S.source.world.M _) (funext hb) (funext hf)).symm
    rw [e]
    refine (S.compare φ b f).trans ?_
    exact iff_of_eq (congrArg (fun e : Env S.target.world.M _ => Formula.satisfies e φ)
      (congrArg₂ (@Env.mk S.target.world.M _) (S.translated b) (S.translated f)).symm)

end Samples
end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
