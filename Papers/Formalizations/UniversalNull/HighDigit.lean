import Formalizations.UniversalNull.ProjectedDigits
import Formalizations.UniversalNull.MarkFloor

/-! Pass from a positive digit to one greater than one before comparing prices across two tables. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Samples Samples.Pricing Samples.Average Samples.Mesh Birth
open YesMetaZFC.SetTheory.InnerModel
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M B R B) (reg : Forest.Regular_d M B R K H z)
    (tab : Pricing.Table_d M w D K T) (real : Realizations Z B R w D V z F T)

def finer {hw : M.IsOmega w} (m : Mesh Z hw) := (1+1)*m+1

theorem higher_digit {hw : M.IsOmega w} (hr : UnitReal_d pairs w r) (m : Mesh Z hw)
    (pos : 0 < digit hr m) : 1 < digit hr (finer Z m) := by
  by_contra! low
  have left := mul_le_mul_of_nonneg_right (Mesh.one_le pos) (Mesh.nonneg (finer Z m))
  rw [one_mul] at left
  exact (grows ((1+1)*m) Mesh.one_pos).not_ge (le_trans left
    (le_trans (coherent hr m (finer Z m))
      (mul_le_mul_of_nonneg_right (add_le_add_left low _) m.nonneg)))

include Z hw onto ord reg tab real in
theoremₛ high_digit (hx : M.mem x D) (hl : M.mem L K) (pl : M.mem p L)
    (m : Mesh Z hw)
    (low : ∀ k, M.mem k w → ∀ Y, Mark_d M T x m.val k Y →
      (∃ p, M.mem p L ∧ M.mem p Y) → ∃ i, M.mem i k) :
    ∃ q a I, Below_d M B R B q p ∧ M.mem q I ∧ M.mem a w ∧
      Mark_d M T x (finer Z m).val a I ∧ ∃ i, M.mem i a ∧ ∃ j, M.mem j i := by
  have hp := ((reg.1 _).mp hl).1 _ pl
  obtain_dep ⟨Ω,gen,gp⟩ := internal_generic_l ord enum onto hp.1 hp.2
  obtain_dep ⟨nz,e,_,_,inj,full,_,law,read⟩ := real Ω gen
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l nz)) hw
  obtain_dep ⟨r,pay⟩ := law.1 _ ((image_member_l e inj full).mpr hx)
  let f := move Z nz e inj full hw nat
  have test (n : Mesh Z hw) :
      ∃ q k Y, Below_d M B R B q p ∧ M.mem q Y ∧ M.mem k w ∧
        Mark_d M T x n.val k Y ∧ e k = (digit pay.1 (f n)).val := by
    have hn := digit_entry pay.1 (f n)
    obtain_dep ⟨k,hk,h⟩ := (full w _).mp (digit pay.1 (f n)).mem
    rw [← h] at hn
    obtain_dep ⟨Y,hy,mk,_⟩ := tab x hx _ n.mem k hk
    obtain_dep ⟨s,gs,sy⟩ := (read _ hx _ pay _ n.mem _ hk _ mk).mpr hn
    obtain_dep ⟨q,gq,qp,qs⟩ := gen.directed p s gp gs
    have hq := gen.proper q gq
    exact ⟨q,k,Y,⟨hq.1,hq.2,qp⟩,((reg.1 _).mp hy).2.1 _ _ (gen.proper _ gs).1
      ⟨hq.1,hq.2,qs⟩ sy,hk,mk,h⟩
  obtain_dep ⟨q,k,Y,qp,qy,hk,mk,eq⟩ := test m
  obtain_dep ⟨i,hi⟩ := low k hk Y mk ⟨q,((reg.1 _).mp hl).2.1 _ _ hp.1 qp pl,qy⟩
  have pos : 0 < digit pay.1 (f m) := (Mesh.pos_iff _).mpr
    ⟨e i,eq ▸ (image_member_l e inj full).mpr hi⟩
  have up := higher_digit nz pay.1 (f m) pos
  have same : f (finer Z m) = finer nz (f m) := by
    simp only [f,finer,move_add,move_mul,move_one]
  obtain_dep ⟨v,a,I,vp,vi,ha,ma,ca⟩ := test (finer Z m)
  rw [← same] at up
  have mem := (Mesh.lt_iff _ _).mp up
  rw [← ca] at mem
  obtain_dep ⟨j,hj,ej⟩ := (full _ _).mp mem
  refine ⟨v,a,I,vp,vi,ha,ma,j,hj,?_⟩
  obtain_dep ⟨b,hb⟩ := (Mesh.pos_iff _).mp
    (show 0 < (1 : Mesh nz nat) from Mesh.one_pos)
  rw [← ej] at hb
  obtain_dep ⟨u,hu,_⟩ := (full _ _).mp hb
  exact ⟨u,hu⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
