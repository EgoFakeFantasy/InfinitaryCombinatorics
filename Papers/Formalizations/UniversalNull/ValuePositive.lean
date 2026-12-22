import Formalizations.UniversalNull.GridSum

/-! A nonzero digit witnesses strict positivity. This property is
independent of the choice of endpoints and yields a uniform frequency
bound on an ultrafilter-large family of trials. -/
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
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh

variable (M : Structure.{u}) in
set_predicate NonzeroValue_d / nonzeroValue_m (r) in M :=
  ⟪∃ n k, entry_sat_l(n,k,r) ∧ ∃ i, i ∈ k⟫

theoremₛ le_positive (hw : M.IsOmega w) (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s)
    (le : ValueLE_d M r s) (pos : NonzeroValue_d M r) : NonzeroValue_d M s := by
  obtain ⟨n,k,nk,has⟩ := pos
  let a : Mesh Z hw := ⟨n,hr.1.input_mem_of_pairMember nk⟩
  have nz : 0 < digit hr a := (pos_iff _).mpr ((digit_at hr (n := a) nk).symm ▸ has)
  apply Classical.byContradiction
  intro bad
  apply nz.not_ge
  apply remove_error ((1+1)*a)
  intro p
  have zero : digit hs p = 0 := eq_of_le_of_ge
    (le_of_not_gt (fun h => bad ⟨_,_,digit_entry hs p,(pos_iff _).mp h⟩)) (Mesh.nonneg _)
  have b := (value_le hr hs).mp le p
  rw [zero,zero_add] at b
  rw [zero_mul,zero_add]
  exact le_trans (coherent hr a p)
    (mul_le_mul_of_nonneg_right (add_le_add_left b _) a.nonneg)

theoremₛ nonzero_freq (lim : Limit_d pairs w H F x s) (pos : NonzeroValue_d M s) :
    ∃ n, M.mem n w ∧ Frequent_d pairs H F n x := by
  obtain ⟨n,k,nk,i,hi⟩ := pos
  obtain ⟨W,wh,cells⟩ := lim.2 n k nk
  refine ⟨n,lim.1.input_mem_of_pairMember nk,W,wh,?_⟩
  intro D dw X votes
  obtain ⟨Y,vy,cell⟩ := cells D dw
  have eq := Z.1.eq_of_same_members X Y fun j => (votes j).trans (vy j).symm
  subst Y
  obtain ⟨C,E,kd,nx,ce⟩ := cell.2.1
  obtainₛ g,fg,read := ⟪d ∈ D ↦ u ∈ C | kpair_sat_l(u,i,d)⟫ using pairs
  case total => exact fun d _ => (pairs).total i d
  case unique => exact fun _ _ _ _ p q => kpair_unique_l M Z.1 p q
  case bound => exact fun d u hd p => (kd u).mpr ⟨i,hi,d,hd,p⟩
  exact ⟨E,nx,CantorMass.trans Z ⟨g,fg,fun a b u au bu =>
    (kpair_injective_l M ((read a u).mp au).2 ((read b u).mp bu).2).2⟩ ce⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
