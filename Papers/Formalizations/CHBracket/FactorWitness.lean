import Formalizations.CHBracket.FactorValues

/-!
# Choosing a successor coordinate from a statement in all fibers

The maximum principle is used in the model. It returns an actual name
in the prescribed pool, without shrinking the given prefix.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
open CountableModels.SetForcing
namespace Transition
variable (J₀ : Transition S γ B R D V)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l J₀.z))
local notation "baseZF" => ZFC.models_zf_l J₀.z
variable {U₀ : S.Domain → Prop}
local notation "Ext" => J₀.extension U₀

theorem witness {n : ℕ} (φ : UnarySchema n) (ρ : Env S n) (i : Fin n)
    (hi : ρ.bound i = J₀.A) (names : ∀ j, Name_d S B (ρ.bound j)) (hx : S.mem x B)
    (valid : ∀ U, Generic_d S B R B U → U x → ∀ η : Env (J₀.extension U) n,
      (∀ j, Qval_d S B R B U (ρ.bound j) (η.bound j)) →
      ∃ y, (J₀.extension U).mem y (η.bound i) ∧ φ.denote η y) :
    ∃ s p, J₀.Cell x s p ∧ ∀ U, Generic_d S B R B U → U x →
      ∀ η : Env (J₀.extension U) n, (∀ j, Qval_d S B R B U (ρ.bound j) (η.bound j)) →
        ∀ y, Qval_d S B R B U s y → φ.denote η y := by
  obtain ⟨e,onto⟩ := J₀.count
  let ψ : Formula 1 n := .existsE (.conj (.mem .newest (Term.bound i).weaken) φ.code.erase)
  have closed : ψ.FreeClosed := by
    exact ⟨⟨rfl,rfl⟩,φ.code.closed⟩
  have force : Forces_d S B R B ψ ρ x := by
    apply forces_countable_l J₀.start.order baseZF e onto ψ closed ρ names hx (J₀.nonzero hx)
    intro U gen gx η vals
    obtain ⟨y,m,d⟩ := valid _ gen gx η vals
    refine (Formula.satisfies_exists_iff _ _).mpr ⟨y,
      (Formula.satisfies_conj_iff _ _ _).mpr ⟨?_,(φ.denote_iff _ _).mp d⟩⟩
    apply (Formula.satisfies_mem_iff _ _ _).mpr
    rw [Definitional.Term.eval_weaken]
    exact m
  have step : Row_next_d S γ B R J₀.b (ρ.bound i) J₀.T J₀.t D V := hi.symm ▸ J₀.next
  obtain ⟨s,p,_,app,hp,_,f⟩ := row_next_witness_l J₀.z J₀.start φ ρ i names step hx force
  refine ⟨s,p,⟨hx,hp,app⟩,?_⟩
  intro U gen gx η vals y vy
  exact (φ.denote_iff _ _).mpr ((forcing_closed_truth_l baseZF J₀.start.order gen
    φ.code.erase φ.code.closed (ρ.push s) (η.push y) (Fin.cases vy vals)).mp ⟨x,gx,f⟩)

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
