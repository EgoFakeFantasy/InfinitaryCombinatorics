import CategoryMinima
import ChainResult
import CheckedLaw

/-! Small witnesses obtained by preserving a property of all old reals. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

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
  intro G z enum onto ω a c P δ b F K D V ch it hd hv U gen η
  obtain ⟨hw,one,_,py,card⟩ := ch
  obtain_dep ⟨S,N,space⟩ := universe_exists z hw
  obtain_dep ⟨j,hj⟩ := size_bound z hw py card space
  have row := it.1.stages c D V hd hv
  obtain ⟨rule,pr⟩ := rules z hw (Definable.factor z θ₀ spec (Definable.nilEnv ω))
  have properRow := row_iteration_proper_l z hw rule pr it c D V hd hv
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward p b gp row.base (row.top p (gen.proper p gp).1)
  obtain_dep ⟨ez,e,chk,all,inj,nat,first,_⟩ :=
    proper_extension_l row.order z gen hw properRow gb one
  obtain_dep ⟨_,f,cf,good⟩ := keep G z enum onto hw space.2 it hd hv gen
  have eq : f = e := by
    funext t
    obtain_dep ⟨s,cs,_⟩ := zf_check_l G (ZFC.models_zf_l z) row.base t
    exact qval_unique_l (cf t s cs) (chk t s cs)
  subst f
  exact read ez nat first ⟨e j,image_injection_l e inj all hj⟩ good η

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
