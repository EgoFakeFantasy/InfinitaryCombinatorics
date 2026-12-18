import CategoryMinima
import ChainResult
import CheckedLaw

/-! Small witnesses obtained by preserving properties of ground families. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Definable

/-- A ground family of size at most ℵ₁ yields a small witness in the
extension when its checked image has the required property. -/
theoremₛ old_family (θ₀ : UnarySchema 2) (spec : Definable.IsProper.{u} θ₀)
    (P₀ : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (R₀ : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    {σ : Sentence}
    (witness : ∀ {G : Structure.{u}} (z : G.Models ZFC) {w a c P},
      GroundCH_d (pairing z) w a c P →
      ∃ Y, G.CardinalLessOrEqual (pairing z) Y a ∧ R₀ G z w Y)
    (keep : CheckedLaw.Transfer.{u} θ₀ true P₀ R₀)
    (read : ∀ {N : Structure.{u}} (C : N.Models ZFC) {w k Y}, N.IsOmega w →
      N.IsHartogsNumber (pairing C) k w → N.CardinalLessOrEqual (pairing C) Y k →
      P₀ N C w Y → ∀ η : Env N 0, Formula.satisfies η σ.formula) :
    Definable.Result.{u} θ₀ σ true := by
  intro G z enum onto ω a c P δ b F K D V ch it hd hv U gen η
  obtain_dep ⟨Y,⟨j,hj⟩,family⟩ := witness z ch
  obtain ⟨hw,one,_⟩ := ch
  have row := it.1.stages c D V hd hv
  obtain ⟨rule,pr⟩ := rules z hw (Definable.factor z θ₀ spec (Definable.nilEnv ω))
  have properRow := row_iteration_proper_l z hw rule pr it c D V hd hv
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward p b gp row.base (row.top p (gen.proper p gp).1)
  obtain_dep ⟨ez,e,chk,all,inj,nat,first,_⟩ :=
    proper_extension_l row.order z gen hw properRow gb one
  obtain_dep ⟨_,f,cf,good⟩ := keep G z enum onto hw family it hd hv gen
  have eq : f = e := by
    funext t
    obtain_dep ⟨s,cs,_⟩ := zf_check_l G (ZFC.models_zf_l z) row.base t
    exact qval_unique_l (cf t s cs) (chk t s cs)
  subst f
  exact read ez nat first ⟨e j,image_injection_l e inj all hj⟩ good η

end Definable

namespace BaireCategory

/-- Terminal use of a property of the image of the old Baire space.
CH bounds the family in the ground and properness keeps its first
Hartogs number. -/
theoremₛ old_reals (θ₀ : UnarySchema 2) (spec : Definable.IsProper.{u} θ₀)
    (P₀ : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    {σ : Sentence}
    (keep : CheckedLaw.Transfer.{u} θ₀ true P₀
      (fun _ C w Y => Structure.IsFunctionSpace (pairing C) Y w w))
    (read : ∀ {N : Structure.{u}} (C : N.Models ZFC) {w k Y}, N.IsOmega w →
      N.IsHartogsNumber (pairing C) k w → N.CardinalLessOrEqual (pairing C) Y k →
      P₀ N C w Y → ∀ η : Env N 0, Formula.satisfies η σ.formula) :
    Definable.Result.{u} θ₀ σ true := by
  refine Definable.old_family θ₀ spec P₀ _ ?_ keep read
  intro G z w a c P ch
  obtain_dep ⟨S,N,space⟩ := universe_exists z ch.1
  exact ⟨N,size_bound z ch.1 ch.2.2.2.1 ch.2.2.2.2 space,space.2⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
