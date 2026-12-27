import Formalizations.MeetingMADNegativeGlobal.NativeDyadicDensityTail
import Formalizations.UniversalNull.MeshOrder
import Mathlib.Tactic.Ring

/-! Finite cardinal arithmetic entirely within the actual model, including
nonstandard internal finite ordinals. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf

/-- Removing two successive bits costs at most a fixed power-set factor.
The fixed second factor is the power set of the internal ordinal two. -/
theorem two_step_power_bound {w t n l P L Q D : M.Domain}
    (hw : M.IsOmega w) (htn : M.SuccessorOf n t) (hnl : M.SuccessorOf l n)
    (_ht : M.mem t w) (_hn : M.mem n w)
    (pP : M.IsPowerSetOf P t) (pL : M.IsPowerSetOf L l)
    (pQ : M.IsPowerSetOf Q ((1+1 : Mesh Z hw).val))
    (prod : M.IsCartesianProduct pairs D P Q) :
    M.CardinalLessOrEqual pairs L D := by
  let o := (0 : Mesh Z hw).val
  let d := (1 : Mesh Z hw).val
  let two := (1+1 : Mesh Z hw).val
  have d_two : M.mem d two := (Mesh.succ (Z:=Z) (hw:=hw) 1).predecessor_mem
  have o_two : M.mem o two :=
    (Mesh.succ (Z:=Z) (hw:=hw) 1 o).mpr (.inl (Mesh.succ_zero (Z:=Z) (hw:=hw)).predecessor_mem)
  have ne : o ≠ d := by
    intro e
    have h : M.mem o d := (Mesh.succ_zero (Z:=Z) (hw:=hw)).predecessor_mem
    rw [← e] at h
    exact KP.mem_irrefl_d kp o h
  have tn : M.MemberSubset t n := fun x h => (htn x).mpr (.inl h)
  have nl : M.MemberSubset n l := fun x h => (hnl x).mpr (.inl h)
  have nt : ¬M.mem n t := fun h => KP.mem_irrefl_d kp n (tn n h)
  have tt : ¬M.mem t t := KP.mem_irrefl_d kp t
  have tne : t ≠ n := fun e => tt (e.symm ▸ htn.predecessor_mem)
  obtainₛ T,tail := ⟪x ∈ l | x ∉ t⟫
  have shape x (hx : M.mem x T) : x=t ∨ x=n := by
    obtain ⟨hl,ht⟩ := (tail x).mp hx
    rcases (hnl x).mp hl with hn | eq
    · rcases (htn x).mp hn with bad | eq
      · exact (ht bad).elim
      · exact .inl (Z.1.eq_of_same_members x t eq)
    · exact .inr (Z.1.eq_of_same_members x n eq)
  obtainₛ g,fg,edge := ⟪x ∈ T ↦ y ∈ two | (x = t ∧ y = o) ∨ (x = n ∧ y = d)⟫ using pairs
  case total =>
    intro x hx
    exact (shape x hx).elim (fun e => ⟨o,.inl ⟨e,rfl⟩⟩) (fun e => ⟨d,.inr ⟨e,rfl⟩⟩)
  case unique =>
    intro x _ y y' e f
    rcases e with ⟨xt,yo⟩ | ⟨xn,yd⟩ <;> rcases f with ⟨xt',yo'⟩ | ⟨xn',yd'⟩
    · exact yo.trans yo'.symm
    · exact (tne (xt.symm.trans xn')).elim
    · exact (tne (xt'.symm.trans xn)).elim
    · exact yd.trans yd'.symm
  case bound =>
    intro x y _ e
    exact e.elim (fun h => h.2.symm ▸ o_two) (fun h => h.2.symm ▸ d_two)
  have inj : M.IsSetInjectionFromTo pairs g T two := by
    refine ⟨fg,?_⟩
    intro x x' y e f
    rcases ((edge x y).mp e).2 with ⟨xt,yo⟩ | ⟨xn,yd⟩ <;>
      rcases ((edge x' y).mp f).2 with ⟨xt',yo'⟩ | ⟨xn',yd'⟩
    · exact xt.trans xt'.symm
    · exact (ne (yo.symm.trans yd')).elim
    · exact (ne (yo'.symm.trans yd)).elim
    · exact xn.trans xn'.symm
  obtain_dep ⟨Pt,pPt⟩ := ZF.exists_powerSet zf T
  obtain_dep ⟨B,prodB⟩ := ZF.exists_cartesianProduct zf pairs P Pt
  exact CantorMass.trans Z (power_split_injection Z (fun x h => nl x (tn x h)) tail pP pL pPt prodB)
    (CantorMass.product Z prodB prod (CantorMass.refl Z P) (ZF.power_injection_l pairs zf pPt pQ inj))

/-- Finite head absorption and a factor-Q tail estimate suffice for
ordinary asymptotic density. The multiplier is chosen before the head:
it is twice the cardinality of Q times the desired multiplier m. -/
theorem scaled_prefix_absorb_exists {w m Q : M.Domain}
    (hw : M.IsOmega w) (hm : M.mem m w)
    (fq : Finite_d pairs w Q) (qne : ∃ x, M.mem x Q) :
    ∃ ms, M.mem ms w ∧
      ∀ H, Finite_d pairs w H → ∃ b, M.mem b w ∧
        ∀ k, M.mem k w → M.MemberSubset b k →
        ∀ R₀ R₁ R U V T,
          Finite_d pairs w R₀ → Finite_d pairs w R₁ → Finite_d pairs w R →
          M.IsDisjoint R₀ R₁ → M.IsUnionOfTwo R R₀ R₁ →
          M.CardinalLessOrEqual pairs R₀ H →
          M.IsCartesianProduct pairs U ms R₁ →
          M.IsCartesianProduct pairs V k Q →
          M.CardinalLessOrEqual pairs U V →
          M.IsCartesianProduct pairs T m R → M.CardinalLessOrEqual pairs T k := by
  let m' : Mesh Z hw := ⟨m,hm⟩
  let q := size Z hw fq
  let two : Mesh Z hw := 1+1
  let ms := (two*q)*m'
  have qp : 0 < q := (size_pos fq).mpr qne
  have tp : 0 < two := lt_trans Mesh.one_pos (Mesh.grows _ Mesh.one_pos)
  refine ⟨ms.val,ms.mem,?_⟩
  intro H fH
  let b := two*(m' * size Z hw fH)
  refine ⟨b.val,b.mem,?_⟩
  intro k hk bk R₀ R₁ R U V T f₀ f₁ fR dis un hsmall prodU prodV leUV prodT
  let k' : Mesh Z hw := ⟨k,hk⟩
  have kb : b ≤ k' := CantorMass.inc Z bk
  have h₀ : size Z hw f₀ ≤ size Z hw fH := (size_le f₀ fH).mpr hsmall
  have head : two*(m' * size Z hw f₀) ≤ k' := le_trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ (Mesh.nonneg _)) (Mesh.nonneg _)) kb
  have fU := ZF.finite_product_l pairs zf hw ms.small f₁ prodU
  have fV := ZF.finite_product_l pairs zf hw k'.small fq prodV
  have le := (size_le (Z:=Z) (hw:=hw) fU fV).mpr leUV
  rw [size_mul ms.small f₁ prodU fU,size_mul k'.small fq prodV fV,size_self,size_self] at le
  have tailScaled : q * (two*(m' * size Z hw f₁)) ≤ q*k' := by
    calc
      _ = ms * size Z hw f₁ := by dsimp only [ms]; ring
      _ ≤ k'*q := le
      _ = q*k' := mul_comm _ _
  have tail : two*(m'*size Z hw f₁) ≤ k' :=
    le_of_not_gt (fun bad => (Mesh.mul_strict qp bad).not_ge tailScaled)
  have totalScaled : two*(m' * size Z hw fR) ≤ two*k' := by
    rw [size_add f₀ f₁ dis un fR]
    calc
      _ = two*(m' * size Z hw f₀) + two*(m' * size Z hw f₁) := by ring
      _ ≤ k'+k' := add_le_add head tail
      _ = two*k' := by dsimp only [two]; ring
  have total : m' * size Z hw fR ≤ k' :=
    le_of_not_gt (fun bad => (Mesh.mul_strict tp bad).not_ge totalScaled)
  have fT := ZF.finite_product_l pairs zf hw m'.small fR prodT
  apply (size_le (Z:=Z) (hw:=hw) fT k'.small).mp
  rw [size_mul m'.small fR prodT fT,size_self,size_self]
  exact total

#print axioms two_step_power_bound
#print axioms scaled_prefix_absorb_exists

end Formalizations.MeetingMADNegativeInner
