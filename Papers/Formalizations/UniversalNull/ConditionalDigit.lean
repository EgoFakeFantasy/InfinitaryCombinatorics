import Formalizations.UniversalNull.GridProduct

/-! If m(x ∧ y) = r m(y) and m(y)>0, an internal precision p
suffices to control the conditional frequency at any specified n. -/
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

theorem fine_error (hr : UnitReal_d pairs w r) {n p c i j : Mesh Z hw}
    (pos : 0 < p) (ip : i ≤ p) (prod : Near (digit hr p*i) (j*p) (c*p)) :
    Near (digit hr n*i) (j*n) (n+i+c*n) := by
  have a := (scaled_digit hr n p).scale i
  have b := prod.scale n
  rw [mul_right_comm (digit hr n),mul_right_comm (digit hr p)] at a
  rw [mul_right_comm j,mul_right_comm c] at b
  refine ((a.trans b).weaken ?_).cancel pos
  rw [add_mul,add_mul,add_mul,mul_comm p i]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ip n.nonneg) le_rfl) le_rfl

theorem coarse_error {l n i j d p y x : Mesh Z hw} (pos : 0 < d) (le : l ≤ n)
    (by' : i*d ≤ p*y ∧ p*y ≤ (i+1)*d)
    (bx : j*d ≤ p*x ∧ p*x ≤ (j+1)*d)
    (ratio : l*y ≤ n*x ∧ n*x ≤ (l+1)*y) :
    Near (l*i) (j*n) (i+n+1) := by
  have up : l*i ≤ (j+1)*n := by
    apply le_of_mul_le_mul_right _ pos
    calc
      _ = l*(i*d) := mul_assoc _ _ _
      _ ≤ l*(p*y) := mul_le_mul_of_nonneg_left by'.1 l.nonneg
      _ = p*(l*y) := mul_left_comm _ _ _
      _ ≤ p*(n*x) := mul_le_mul_of_nonneg_left ratio.1 p.nonneg
      _ = p*x*n := by ac_rfl
      _ ≤ (j+1)*d*n := mul_le_mul_of_nonneg_right bx.2 n.nonneg
      _ = _ := mul_right_comm _ _ _
  have low : j*n ≤ (l+1)*(i+1) := by
    apply le_of_mul_le_mul_right _ pos
    calc
      _ = j*d*n := mul_right_comm _ _ _
      _ ≤ p*x*n := mul_le_mul_of_nonneg_right bx.1 n.nonneg
      _ = p*(n*x) := by ac_rfl
      _ ≤ p*((l+1)*y) := mul_le_mul_of_nonneg_left ratio.2 p.nonneg
      _ = (l+1)*(p*y) := mul_left_comm _ _ _
      _ ≤ (l+1)*((i+1)*d) := mul_le_mul_of_nonneg_left by'.2 (nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  rw [add_mul,one_mul] at up
  rw [mul_add,mul_one,add_mul,one_mul,add_assoc] at low
  exact ⟨le_trans up (add_le_add_right (le_trans (le_add_of_nonneg_left i.nonneg)
    (le_add_of_nonneg_right one_pos.le)) _),le_trans low
    (add_le_add_right (by rw [← add_assoc]; exact add_le_add_left (add_le_add_right le i) _) _)⟩

theorem big_digit (hs : UnitReal_d pairs w s) (nz : NonzeroValue_d M s) (a : Mesh Z hw) :
    ∃ p : Mesh Z hw, 0 < p ∧ a ≤ digit hs p := by
  obtain ⟨m,i,mi,inh⟩ := nz
  let n : Mesh Z hw := ⟨m,hs.1.input_mem_of_pairMember mi⟩
  have hi : 0 < digit hs n := (pos_iff _).mpr ((digit_at hs (n := n) mi).symm ▸ inh)
  have hn := lt_of_lt_of_le hi (digit_le hs n)
  let p := (a+1)*n
  refine ⟨p,product_pos (lt_of_le_of_lt a.nonneg (grows a one_pos)) hn,?_⟩
  have le : 1*p ≤ (digit hs p+1)*n :=
    le_trans (mul_le_mul_of_nonneg_right (one_le hi) p.nonneg) (coherent hs n p)
  rw [one_mul] at le
  exact le_of_add_le_add_right (le_of_mul_le_mul_right le hn)

theorem factor_digit (hr : UnitReal_d pairs w r) {l n i j d p y x c : Mesh Z hw}
    (hd : 0 < d) (hp : 0 < p) (ip : i ≤ p) (le : l ≤ n)
    (by' : i*d ≤ p*y ∧ p*y ≤ (i+1)*d)
    (bx : j*d ≤ p*x ∧ p*x ≤ (j+1)*d)
    (ratio : l*y ≤ n*x ∧ n*x ≤ (l+1)*y)
    (prod : Near (digit hr p*i) (j*p) (c*p)) (big : n+c*n+n+1 ≤ i) :
    Near (digit hr n) l (1+1+1) := by
  have h := (fine_error (n := n) hr hp ip prod).trans (coarse_error hd le by' bx ratio).symm
  have hi := lt_of_lt_of_le (lt_of_le_of_lt (nonneg _) (grows _ one_pos)) big
  refine (h.weaken ?_).cancel hi
  calc
    _ = i+i+(n+c*n+n+1) := by ac_rfl
    _ ≤ i+i+i := add_le_add_right big _
    _ = _ := by rw [add_mul,add_mul,one_mul]

end Mesh
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
