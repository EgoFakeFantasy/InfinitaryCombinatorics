import Formalizations.UniversalNull.GridSum
import Formalizations.UniversalNull.CheckedState

/-! Preservation and reflection of finite-grid arithmetic by the check
map. Both meshes and trial sizes are taken in the relevant model. -/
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
include Z Z' inj all hw hw'

def move (a : Mesh Z hw) : Mesh Z' hw' :=
  ⟨ι a.val,(member).mpr a.mem⟩

local_alias "mv" => move Z Z' ι inj all hw hw'

theoremₛ move_onto (b : Mesh Z' hw') : ∃ a : Mesh Z hw, (mv) a = b := by
  obtain ⟨n,hn,e⟩ := (all w b.val).mp b.mem
  exact ⟨⟨n,hn⟩,Mesh.ext e⟩

theoremₛ move_le (a b : Mesh Z hw) : (mv) a ≤ (mv) b ↔ a ≤ b := by
  rw [← not_lt,← not_lt,Mesh.lt_iff,Mesh.lt_iff]
  exact not_congr (member)

theoremₛ move_zero : (mv) 0 = 0 := by
  apply Mesh.ext
  apply Z'.1.eq_of_same_members
  intro y
  exact ⟨fun h => ((all _ y).mp h).elim fun x h => (Mesh.empty x h.1).elim,
    fun h => (Mesh.empty y h).elim⟩

theoremₛ move_one : (mv) 1 = 1 := by
  have h := image_successor_l ι inj all (hEN := Z'.1) Z.1
    (succ_zero (Z := Z) (hw := hw))
  have e : ι (0 : Mesh Z hw).val = (0 : Mesh Z' hw').val :=
    congrArg Mesh.val (move_zero Z Z' ι inj all hw hw')
  rw [e] at h
  exact Mesh.ext (Z'.1.eq_of_same_members _ _ fun i =>
    (h i).trans ((succ_zero (Z := Z') (hw := hw') i).symm))

theoremₛ move_card {a : Mesh Z hw} (h : M.IsCardinalOf pairs a.val X) :
    N₀.IsCardinalOf tar ((mv) a).val (ι X) := by
  obtain ⟨f,hf⟩ := h.2
  obtain ⟨g,hg⟩ := h.2.symm zf pairs
  exact ⟨((mv) a).cardinal,ZF.equinumerous_of_cardinalLessOrEqual (ZFC.models_zf_l Z') tar
    ⟨ι f,image_injection_l ι inj all hf.1⟩ ⟨ι g,image_injection_l ι inj all hg.1⟩⟩

theoremₛ move_mul (a b : Mesh Z hw) : (mv) (a*b) = (mv) a * (mv) b := by
  obtain ⟨X,Y,A,x,y,pd,h⟩ := mul_spec a b
  exact (mul_eq ⟨ι X,ι Y,ι A,move_card Z Z' ι inj all hw hw' x,move_card Z Z' ι inj all hw hw' y,
    image_product_l ι inj all pd,move_card Z Z' ι inj all hw hw' h⟩).symm

theoremₛ move_add (a b : Mesh Z hw) : (mv) (a+b) = (mv) a + (mv) b := by
  obtain ⟨X,Y,A,x,y,dis,un,h⟩ := sum_spec a b
  refine (sum_eq ⟨ι X,ι Y,ι A,move_card Z Z' ι inj all hw hw' x,move_card Z Z' ι inj all hw hw' y,
    ?_,?_,move_card Z Z' ι inj all hw hw' h⟩).symm
  · rintro v ⟨vx,vy⟩
    obtain ⟨u,hx,rfl⟩ := (all X v).mp vx
    exact dis u ⟨hx,(member).mp vy⟩
  intro v
  constructor
  · intro va
    obtain ⟨u,hu,rfl⟩ := (all A v).mp va
    exact ((un u).mp hu).imp (member).mpr (member).mpr
  rintro (vx|vy)
  · obtain ⟨u,hu,rfl⟩ := (all X v).mp vx
    exact (member).mpr ((un u).mpr (.inl hu))
  obtain ⟨u,hu,rfl⟩ := (all Y v).mp vy
  exact (member).mpr ((un u).mpr (.inr hu))

end Mesh
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
