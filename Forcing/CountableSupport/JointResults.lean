import ChainResult

/-! Combining calculations obtained for the same forcing history and generic. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Definable

/-- A joint conclusion about one extension, with one copy of the
language and no change to either constituent sentence. -/
noncomputable def joint (σ τ : Sentence) : Sentence :=
  ⟨.conj σ.formula τ.formula,⟨σ.freeClosed,τ.freeClosed⟩⟩

theoremₛ joint_iff (η : Env M 0) (σ τ : Sentence) :
    Formula.satisfies η (joint σ τ).formula ↔
      Formula.satisfies η σ.formula ∧ Formula.satisfies η τ.formula :=
  Formula.satisfies_conj_iff η _ _

theoremₛ Result.jointly {θ : UnarySchema 2} {σ τ : Sentence} {cs}
    (left : Result.{u} θ σ cs) (right : Result.{u} θ τ cs) :
    Result.{u} θ (joint σ τ) cs := by
  intro G z enum onto w k c P δ b F K D V ch it hd hv U gen η
  exact (joint_iff η σ τ).mpr ⟨left G z enum onto ch it hd hv gen η,
    right G z enum onto ch it hd hv gen η⟩

theoremₛ split_joint {σ τ : Sentence} (h : M.Models (Values.withSentence (joint σ τ))) :
    M.Models (Values.withSentence σ) ∧ M.Models (Values.withSentence τ) := by
  have both := h.2 (joint σ τ) (.inr rfl)
  rw [Structure.satisfiesSentence_iff] at both
  have law f := (joint_iff (M := M) ⟨Fin.elim0,f⟩ σ τ).mp (both f)
  constructor
  · refine ⟨h.1,fun s hs => ?_⟩
    rcases hs with hz | rfl
    · exact h.2 s (.inl hz)
    rw [Structure.satisfiesSentence_iff]
    exact fun f => (law f).1
  refine ⟨h.1,fun s hs => ?_⟩
  rcases hs with hz | rfl
  · exact h.2 s (.inl hz)
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (law f).2

/-- Uniqueness of the two Hartogs iterates of ω in a given structure. -/
theoremₛ align_base {w k c P v j d Q}
    (a : Values.BaseValues_d pairs w k c P) (b : Values.BaseValues_d pairs v j d Q) :
    w = v ∧ k = j ∧ c = d ∧ P = Q := by
  have unique {r s t} (h : M.IsHartogsNumber pairs r t) (g : M.IsHartogsNumber pairs s t) : r = s :=
    Z.1.eq_of_same_members r s fun i =>
      ⟨fun hi => (g.2 i (h.1.mem hi)).mpr ((h.2 i (h.1.mem hi)).mp hi),
       fun hi => (h.2 i (g.1.mem hi)).mpr ((g.2 i (g.1.mem hi)).mp hi)⟩
  have eq := Z.1.eq_of_same_members w v (fun i => ⟨a.1.2 _ b.1.1 i,b.1.2 _ a.1.1 i⟩)
  subst v
  have eq' := unique (r := k) (s := j) (t := w) a.2.1 b.2.1
  subst j
  exact ⟨rfl,rfl,unique (t := k) a.2.2.1 b.2.2.1,
    Z.1.eq_of_same_members P Q (fun x => (a.2.2.2.1 x).trans (b.2.2.2.1 x).symm)⟩

end Definable

end InfinitaryCombinatorics.CountableSupport
