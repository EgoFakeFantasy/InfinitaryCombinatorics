import Formalizations.UniversalNull.GridSum

/-! Passing from absolute counts with a fixed finite error to any
prescribed coarser mesh. The error after rescaling is at most three
mesh units, independently of the finite family of tests. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} {Z : M.Models ZFC}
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
variable {hw : M.IsOmega w}
namespace Mesh

def buffer (c m : Mesh Z hw) := c*m + (m+c) + c*m

theorem large_trial {d c m : Mesh Z hw} (h : Near d (buffer c m + 1 + c) c) :
    buffer c m < d := by
  exact step.mpr (le_of_add_le_add_right h.2)

theorem cell_close {n l x d : Mesh Z hw} (h : l*d ≤ n*x ∧ n*x ≤ (l+1)*d) :
    Near (x*n) (l*d) d := by
  rw [mul_comm x]
  rw [add_mul,one_mul] at h
  exact ⟨h.2,le_trans h.1 (le_add_of_nonneg_right d.nonneg)⟩

theorem scaled_digit (hr : UnitReal_d pairs w r) (n p : Mesh Z hw) :
    Near (digit hr n * p) (digit hr p * n) (n+p) := by
  have a := coherent hr n p
  have b := coherent hr p n
  rw [add_mul,one_mul] at a b
  exact ⟨le_trans a (add_le_add_right (le_add_of_nonneg_right p.nonneg) _),
    le_trans b (add_le_add_right (le_add_of_nonneg_left n.nonneg) _)⟩

theorem rescale (hr : UnitReal_d pairs w r) {c m n p x d l : Mesh Z hw}
    (big : buffer c m < d) (nm : n ≤ m) (hd : Near d p c) (hx : Near x (digit hr p) c)
    (cell : l*d ≤ n*x ∧ n*x ≤ (l+1)*d) :
    Near (digit hr n) l (1+1+1) := by
  have first := hd.scale (digit hr n)
  rw [mul_comm d,mul_comm p] at first
  have h := (((first.trans (scaled_digit hr n p)).trans (hx.scale n).symm).trans (cell_close cell))
  have err : c*digit hr n + (n+p) + c*n + d ≤ (1+1+1)*d := by
    calc
      _ ≤ c*m + (m+(d+c)) + c*m + d := by
        exact add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (le_trans (digit_le hr n) nm) c.nonneg)
          (add_le_add nm hd.2)) (mul_le_mul_of_nonneg_left nm c.nonneg)) le_rfl
      _ = buffer c m + d + d := by unfold buffer; ac_rfl
      _ ≤ d + d + d := add_le_add (add_le_add big.le le_rfl) le_rfl
      _ = _ := by rw [add_mul,add_mul,one_mul]
  have pos : 0 < d := lt_of_le_of_lt (nonneg _) big
  have e := h.weaken err
  constructor
  · apply le_of_mul_le_mul_right _ pos
    rw [add_mul]
    exact e.1
  apply le_of_mul_le_mul_right _ pos
  rw [add_mul]
  exact e.2

end Mesh
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
