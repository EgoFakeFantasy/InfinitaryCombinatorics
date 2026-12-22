import Formalizations.UniversalNull.MeshMap
import Formalizations.UniversalNull.SumOfErrors

/-! Reflect only finitely many readings at a time. The extension may
supply a new real and new witness sets for the bands. -/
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
variable {r' s' t' : N₀.Domain}

theoremₛ moved_digit (n k : Mesh Z hw) (hr : UnitReal_d tar (ι w) r')
    (nk : Entry_d N₀ (ι n.val) (ι k.val) r') : digit hr ((mv) n) = (mv) k :=
  Mesh.ext (digit_at hr (n := (mv) n) nk)

theoremₛ reflect_cross (n k m l : Mesh Z hw) (hr : UnitReal_d tar (ι w) r')
    (nk : Entry_d N₀ (ι n.val) (ι k.val) r') (ml : Entry_d N₀ (ι m.val) (ι l.val) r') :
    k*m ≤ (l+1)*n := by
  have e := coherent hr ((mv) n) ((mv) m)
  rw [moved_digit Z Z' ι inj all hw hw' n k hr nk,moved_digit Z Z' ι inj all hw hw' m l hr ml] at e
  apply (move_le Z Z' ι inj all hw hw' _ _).mp
  rw [move_mul,move_mul,move_add,move_one]
  exact e

theoremₛ reflect_sum (n i j k : Mesh Z hw) (hr : UnitReal_d tar (ι w) r')
    (hs : UnitReal_d tar (ι w) s') (ht : UnitReal_d tar (ι w) t')
    (ad : RealSum_d tar (ι w) r' s' t') (ni : Entry_d N₀ (ι n.val) (ι i.val) r')
    (nj : Entry_d N₀ (ι n.val) (ι j.val) s') (nk : Entry_d N₀ (ι n.val) (ι k.val) t') :
    Near (i+j) k (1+1) := by
  have e := sum_error hr hs ht ad ((mv) n)
  rw [moved_digit Z Z' ι inj all hw hw' n i hr ni,moved_digit Z Z' ι inj all hw hw' n j hs nj,
    moved_digit Z Z' ι inj all hw hw' n k ht nk] at e
  unfold Near
  rw [← move_le Z Z' ι inj all hw hw' (i+j),← move_le Z Z' ι inj all hw hw' k]
  simp only [move_add,move_one]
  exact e

theoremₛ transfer_real (hr : UnitReal_d pairs w r) : UnitReal_d tar (ι w) (ι r) := by
  have f : N₀.IsSetFunctionFromTo tar (ι r) (ι w) (ι w) := image_function_l ι inj all hr.1
  apply real_of_bounds Z' hw' f
  · intro a b ab
    obtain ⟨n,rfl⟩ := move_onto Z Z' ι inj all hw hw' a
    obtain ⟨k,rfl⟩ := move_onto Z Z' ι inj all hw hw' b
    have e := Mesh.ext (b := k) (digit_at hr (n := n) ((edge _ _ _).mpr ab))
    exact (move_le Z Z' ι inj all hw hw' _ _).mpr (e ▸ digit_le hr n)
  intro a b c d ab cd
  obtain ⟨n,rfl⟩ := move_onto Z Z' ι inj all hw hw' a
  obtain ⟨k,rfl⟩ := move_onto Z Z' ι inj all hw hw' b
  obtain ⟨m,rfl⟩ := move_onto Z Z' ι inj all hw hw' c
  obtain ⟨l,rfl⟩ := move_onto Z Z' ι inj all hw hw' d
  have ek := Mesh.ext (b := k) (digit_at hr (n := n) ((edge _ _ _).mpr ab))
  have el := Mesh.ext (b := l) (digit_at hr (n := m) ((edge _ _ _).mpr cd))
  have e := (move_le Z Z' ι inj all hw hw' _ _).mpr (coherent hr n m)
  rw [ek,el,move_mul,move_mul,move_add,move_one] at e
  exact e

theoremₛ transfer_sum (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s)
    (ht : UnitReal_d pairs w t) (ad : RealSum_d pairs w r s t) :
    RealSum_d tar (ι w) (ι r) (ι s) (ι t) := by
  have h {y : M.Domain} (hy : UnitReal_d pairs w y) := transfer_real Z Z' ι inj all hw hw' hy
  apply real_sum (h hr) (h hs) (h ht) (1+1 : Mesh Z' hw')
  intro a
  obtain ⟨n,rfl⟩ := move_onto Z Z' ι inj all hw hw' a
  have e {x} (hx : UnitReal_d pairs w x) : digit (h hx) ((mv) n) = (mv) (digit hx n) :=
    moved_digit Z Z' ι inj all hw hw' n _ _ ((edge _ _ _).mp (digit_entry hx n))
  rw [e hr,e hs,e ht]
  have orig := sum_error hr hs ht ad n
  have k := (move_le Z Z' ι inj all hw hw' _ _).mpr orig.1
  have l := (move_le Z Z' ι inj all hw hw' _ _).mpr orig.2
  simp only [move_add,move_one] at k l
  exact ⟨k,l⟩

end Mesh
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
