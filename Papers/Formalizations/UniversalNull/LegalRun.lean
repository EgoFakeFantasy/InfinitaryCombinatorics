import Formalizations.UniversalNull.PetalBounds
import YesMetaZFC.SetTheory.Combinatorics.SequenceTree
import YesMetaZFC.SetTheory.Ord.Code.Parity

/-! A move can record the diagram and every chosen incoming arrow. Its legality is evaluated on the exact earlier function graph, including at limit positions. -/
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
open YesMetaZFC.SetTheory.Combinatorics
variable {θ θ₀ θ₁ Δ : M.Domain}
variable (reg : M.IsRegularCardinal pairs k) (ak : M.mem a k)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate LegalRun_d / legalRun_m (k X L s) in M using I₀ :=
  ⟪tr_node_sat_l(k,X,s) ∧ ∀ i x, entry_sat_l(i,x,s) →
    ∃ t, t ⊆ s ∧ Formula.satisfies_isFunctionFromTo_iff(t,i,X) ∧ entry_sat_l(t,x,L)⟫

variable (M : Structure.{u}) in
set_predicate LastMove_d / lastMove_m (s x) in M :=
  ⟪∃ i, entry_sat_l(i,x,s) ∧ ∀ j y, entry_sat_l(j,y,s) → ¬ i ∈ j⟫

theoremₛ run_inclusion (sub : M.MemberSubset s t) (ix : ent i x s) : ent i x t := by
  obtain_dep ⟨p,px,hp⟩ := ix
  exact ⟨p,px,sub _ hp⟩

include reg in
theoremₛ last_move_unique (node : Tr_node_d pairs k X s) (ex : LastMove_d M s x)
    (ey : LastMove_d M s y) : x = y := by
  obtain_dep ⟨θ,hθ,fs⟩ := node
  obtain_dep ⟨i,ix,hi⟩ := ex
  obtain_dep ⟨j,jy,hj⟩ := ey
  rcases (reg.1.1.mem hθ).compare_eq_l Z.1 (fs.input_mem_of_pairMember ix)
      (fs.input_mem_of_pairMember jy) with rfl | ij | ji
  · exact fs.1.2 _ _ _ ix jy
  · exact (hi _ _ jy ij).elim
  exact (hj _ _ ix ji).elim

include reg in
theoremₛ run_append (r : LegalRun_d pairs k X L s) (hx : M.mem x X) (ok : ent s x L) :
    ∃ t, LegalRun_d pairs k X L t ∧ LastMove_d M t x ∧ M.MemberSubset s t := by
  obtain_dep ⟨⟨θ,hθ,fs⟩,good⟩ := r
  obtain_dep ⟨η,suc⟩ := KP.exists_successor kp θ
  have hη := oc_succ_in_lim_l kp reg.isLimitOrdinal hθ suc
  obtain_dep ⟨t,ft,app⟩ := tr_append_l pairs kp (reg.1.1.mem hθ) suc fs hx
  have sub : M.MemberSubset s t := by
    intro p hp
    obtain_dep ⟨i,y,pi⟩ := fs.1.1 _ hp
    obtain_dep ⟨q,qi,hq⟩ := (app i y).mpr (.inl ⟨p,pi,hp⟩)
    exact (pairs).unique qi pi ▸ hq
  refine ⟨t,⟨⟨η,hη,ft⟩,?_⟩,⟨θ,(app θ x).mpr (.inr ⟨rfl,rfl⟩),?_⟩,sub⟩
  · intro i y iy
    rcases (app i y).mp iy with old | ⟨rfl,rfl⟩
    · obtain_dep ⟨v,vs,fv,vy⟩ := good _ _ old
      exact ⟨v,fun p hp => sub p (vs p hp),fv,vy⟩
    exact ⟨s,sub,fs,ok⟩
  intro j y jy hj
  rcases (app j y).mp jy with old | ⟨rfl,rfl⟩
  · exact KP.mem_irrefl_d kp θ ((reg.1.1.mem hθ).transitive _ (fs.input_mem_of_pairMember old) _ hj)
  exact KP.mem_irrefl_d kp _ hj

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
