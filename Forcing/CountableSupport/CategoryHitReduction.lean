import CategoryPositive

/-! One pair of maps compares both kinds of slalom relations. -/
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
open WidthCoding

/-- The dual of eventual difference reduces to localization.
Use the maps of the anti-localization reduction in reverse order.
Capture implies a hit even when the given width has zeros. -/
theoremₛ hit_reduction (hw : M.IsOmega w)
    {R C : M.Domain → M.Domain → Prop} {P : M.Domain → Prop}
    (diff : ∀ x y, R x y ↔ ¬ Stem.Matches_d M w x y)
    (capture : ∀ g s, C g s ↔ Captures M w g s)
    (width : M.IsSetFunctionFromTo pairs h w w) (src : ∀ s, M.mem s X ↔ P s)
    (bound : ∀ s, P s → Bounded pairs w h s) :
    (functions pairs w R).dual.Reduces (WidthCoding.localization pairs w P C) pairs := by
  obtain_dep ⟨a,b,fa,fb,law⟩ := to_functions Z hw diff width src bound
  refine ⟨b,a,fb,fa,fun f g s q ff sl fg sq hit no => ?_⟩
  obtain_dep ⟨v,fv,key⟩ := fb.2 f ff
  obtain_dep ⟨_,_,fn⟩ := fb.1
  have eq := fn.1.2 f v g key fg
  subst v
  exact (diff s g).mp (law s q f g sl ff sq fg no)
    (matches_of_capture Z hw fv ((capture g s).mp hit))

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
