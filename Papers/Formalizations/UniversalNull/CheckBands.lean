import Formalizations.UniversalNull.MeshReflection
import Formalizations.UniversalNull.Disintegrated

/-! Reflection of conditional frequency bounds. Only the two finite
sets and the mesh indices are old. Injections witnessing inequalities
between their products may be new. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}

variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
namespace Mesh
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (hw : M.IsOmega w) (hw' : N₀.IsOmega (ι w))
local_alias "tar" => kpair_interpretation_l N₀ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "member" => image_member_l ι inj all
local_alias "mv" => move Z Z' ι inj all hw hw'
include Z Z' inj all hw hw'

theoremₛ move_size (fd : fin D) (fd' : Finite_d tar (ι w) (ι D)) :
    (mv) (size Z hw fd) = size Z' hw' fd' :=
  (size_eq fd' (move_card Z Z' ι inj all hw hw' (size_spec fd)).2).symm

theoremₛ reflect_band (n l : Mesh Z hw) (fd : fin D) (fd' : Finite_d tar (ι w) (ι D))
    (sub : M.MemberSubset X D) (h : Band_d tar (ι n.val) (ι l.val) (ι D) (ι X)) :
    Band_d pairs n.val l.val D X := by
  have fx := ZF.finite_subset_l pairs zf fd sub
  have sub' := (image_subset_iff_l ι inj all).mpr sub
  have fx' := ZF.finite_subset_l tar (ZFC.models_zf_l Z') fd' sub'
  have huge := (within_iff ((mv) n) ((mv) l) fd' fx' sub').mp h
  apply (within_iff n l fd fx sub).mpr
  refine ⟨(move_le Z Z' ι inj all hw hw' _ _).mp huge.1,
    (move_le Z Z' ι inj all hw hw' _ _).mp ?_,(move_le Z Z' ι inj all hw hw' _ _).mp ?_⟩
  · rw [move_mul,move_mul,move_size Z Z' ι inj all hw hw' fd fd',
      move_size Z Z' ι inj all hw hw' fx fx']
    exact huge.2.1
  rw [move_mul,move_mul,move_add,move_one,move_size Z Z' ι inj all hw hw' fd fd',
    move_size Z Z' ι inj all hw hw' fx fx']
  exact huge.2.2

theoremₛ move_near {a b c : Mesh Z hw} (close : Near a b c) :
    Near ((mv) a) ((mv) b) ((mv) c) := by
  have h := (move_le Z Z' ι inj all hw hw' _ _).mpr close.1
  have g := (move_le Z Z' ι inj all hw hw' _ _).mpr close.2
  rw [move_add] at h g
  exact ⟨h,g⟩

end Mesh
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
