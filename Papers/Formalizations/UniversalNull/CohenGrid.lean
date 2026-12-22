import Formalizations.UniversalNull.TraceTickets
import Formalizations.UniversalNull.Swap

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
variable (alphabet : prod Y T w)
    (strings : ∀ p, M.mem p F ↔ Fn_d pairs w w Y p)
    (ord : Cond_order_d M B R z) (ed : M.MemberSubset e B) (dd : M.MemberSubset d B)
local_alias "step" => ord.trans

section
variable (M : Structure.{u})
set_predicate Cell_d / cell_m (e d F L a p x) in M :=
  ⟪x ∈ e ∧ a ∈ d ∧ p ∈ F ∧ answer_sat_l(L,a,p,x)⟫
set_predicate CohenGrid_d / cohenGrid_m (e d R F L) in M :=
  ⟪(∀ u ∈ e, ∃ a p x, Cell_d(e,d,F,L,a,p,x) ∧ entry_sat_l(x,u,R)) ∧
    (∀ a p x, Cell_d(e,d,F,L,a,p,x) → ∀ b ∈ d,
      entry_sat_l(x,b,R) ↔ entry_sat_l(a,b,R)) ∧
    (∀ a p x, Cell_d(e,d,F,L,a,p,x) → ∀ b ∈ d, entry_sat_l(b,a,R) →
      ∀ q ∈ F, p ⊆ q → ∃ y, Cell_d(e,d,F,L,b,q,y) ∧ entry_sat_l(y,x,R)) ∧
    ∀ a p x, Cell_d(e,d,F,L,a,p,x) → ∀ b q y, Cell_d(e,d,F,L,b,q,y) →
      ∀ r ∈ e, entry_sat_l(r,x,R) → entry_sat_l(r,y,R) →
        ∀ i u v, entry_sat_l(i,u,p) → entry_sat_l(i,v,q) → Formula.satisfies_extensionalEq_iff_eq(u,v)⟫
end

include hw in
theoremₛ finite_coords (hp : Fn_d pairs w w Y p) :
    ∃ m, M.mem m w ∧ ∀ i y, ent i y p → M.mem i m := by
  obtainₛ A,cut := ⟪i ∈ w | ∃ y, entry_sat_l(i,y,p)⟫
  obtainₛ f,ff,read := ⟪u ∈ p ↦ i ∈ A | ∃ y, kpair_sat_l(u,i,y)⟫ using pairs
  case total => exact hp.1.1.1
  case unique =>
    rintro u _ i j ⟨y,iy⟩ ⟨t,jt⟩
    exact (kpair_injective_l M iy jt).1
  case bound =>
    rintro u i hu ⟨y,iy⟩
    have ip : ent i y p := ⟨u,iy,hu⟩
    exact (cut i).mpr ⟨(hp.1.2 i y ip).1,y,ip⟩
  have small := ZF.finite_image_l pairs zf hw hp.2 ff (by
    intro i hi
    obtain_dep ⟨_,y,u,iy,hu⟩ := (cut i).mp hi
    exact ⟨u,hu,(read u i).mpr ⟨hu,y,iy⟩⟩)
  obtain_dep ⟨m,hm,bound⟩ := ZF.finite_nat_bound_l pairs zf hw small (fun i h => ((cut i).mp h).1)
  exact ⟨m,hm,fun i y ip => bound i ((cut i).mpr ⟨(hp.1.2 i y ip).1,y,ip⟩)⟩

include hw in
theoremₛ free_coord (hp : Fn_d pairs w w Y p) (hl : M.mem l w) :
    ∃ i, M.mem i w ∧ ¬ M.mem i l ∧ ¬ ∃ y, ent i y p := by
  obtain_dep ⟨m,hm,bound⟩ := finite_coords Z hw hp
  obtain_dep ⟨i,hi,mi,li⟩ := join_nat Z hw hm hl
  exact ⟨i,hi,fun h => KP.mem_irrefl_d kp i (li i h),
    fun ⟨y,iy⟩ => KP.mem_irrefl_d kp i (mi i (bound i y iy))⟩

variable (grid : CohenGrid_d M e d R F L)
include hw alphabet strings grid in
theoremₛ fill_coord (cell : Cell_d M e d F L a p x)
    (hb : M.mem b d) (ba : ent b a R)
    (hi : M.mem i w) (empty : ¬ ∃ y, ent i y p) (hc : M.mem c T) (hn : M.mem n w) :
    ∃ y q u, Cell_d M e d F L b q y ∧ ent y x R ∧ KPair_d M u c n ∧ ent i u q := by
  obtain_dep ⟨u,h⟩ := (pairs).total c n
  have hu := (alphabet u).mpr ⟨c,hc,n,hn,h⟩
  obtain_dep ⟨q,hq,pq,iq⟩ := ZF.fn_insert_l pairs zf hw ((strings p).mp cell.2.2.1) hi hu empty
  obtain_dep ⟨y,cy,yx⟩ := grid.2.2.1 a p x cell b hb ba q ((strings q).mpr hq) pq
  exact ⟨y,q,u,cy,yx,h,iq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
