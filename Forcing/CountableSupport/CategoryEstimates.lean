import CategoryCapture
import CategoryIdentities

/-! From common matches and eventual bounds to additivity and covering. -/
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
open InternalRelation

/-- Convert the negative lower bound on 𝔟 into a common witness. -/
theoremₛ bounded_at (bn : Values.UnbLeast_d pairs w b) (kb : M.mem k b) :
    BoundedAt_d pairs w k := by
  intro A size family
  apply Classical.byContradiction
  intro no
  apply bn.2.2 k kb A size
  refine ⟨family,fun g fg => ?_⟩
  apply Classical.byContradiction
  intro none
  exact no ⟨g,fg,fun f hf => Classical.byContradiction fun bad => none ⟨f,hf,bad⟩⟩

theoremₛ two_ways (hw : M.IsOmega w) (bn : Values.UnbLeast_d pairs w b)
    (hits : ∀ k, M.mem k b → MatchesAt_d pairs w k) : Stem.TwoWays_d pairs w b := by
  intro k kb A size family
  obtain_dep ⟨g,fg,le⟩ := bounded_at Z bn kb A size family
  exact ⟨avoids_of_bound Z hw fg le,hits k kb A size family⟩

/-- The lower estimate on the additivity number only needs matching
below the proposed bound, and boundedness below 𝔟. -/
theoremₛ add_lower (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (ad : Add_d pairs w S N a) (bn : Values.UnbLeast_d pairs w b)
    (cv : Cov_d pairs w S N c) (ord : M.IsOrdinal l) (le : l = b ∨ M.mem l b)
    (hits : ∀ k, M.mem k l → MatchesAt_d pairs w k) : l = a ∨ M.mem l a := by
  rcases KP.ordinal_trichotomy_l kp ord ad.1.1 with eq | lt | al
  · exact .inl eq
  · exact .inr lt
  have ab : M.mem a b := le.elim (fun e => e ▸ al) (fun h => bn.1.1.transitive l h a al)
  rcases (add_eq_min Z hw space ad bn cv).2.2 with eq | eq
  · exact (KP.mem_irrefl_d kp b (eq ▸ ab)).elim
  have lo := below_cov Z hw space ad.1.1 (bounded_at Z bn ab) (hits a al)
  subst c
  exact (below_iff.mp lo cv.2.1).elim

theoremₛ high_cover (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (py : M.IsPowerSetOf P w) (card : M.IsCardinalOf pairs c P)
    (bn : Values.UnbLeast_d pairs w c) (hits : ∀ k, M.mem k c → MatchesAt_d pairs w k) :
    Cov_d pairs w S N c := by
  apply (minimum_iff (S := membership M w S N)).mp
  exact ⟨card.1,singletons Z hw space card.1.1 (size_bound Z hw py card space),
    fun k hk => below_cov Z hw space (card.1.1.mem hk) (bounded_at Z bn hk) (hits k hk)⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
