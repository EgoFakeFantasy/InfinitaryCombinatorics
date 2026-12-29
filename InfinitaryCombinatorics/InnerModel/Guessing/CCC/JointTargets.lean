import InfinitaryCombinatorics.InnerModel.Guessing.CCC.LocalSyntax

/-!
# Two forcing assertions with one row of ground check names

The five existential quantifiers come before the conjunction. This
selects the same names for both failures at the given condition.
-/
noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

attribute [local simp] target_m_freeClosed in
set_predicate CheckedNotG / checkedNotG_m (B R z p a c m n e) in M
    using (5 : Nat), (target_m false), (target_m_freeClosed false) :=
  ⟪force_at_anchor_sat_l(rowₛ[a,c,m,n,e] ,B,R,z,p,B)⟫

attribute [local simp] target_m_freeClosed in
set_predicate CheckedNotPr / checkedNotPr_m (B R z p a c m n e) in M
    using (5 : Nat), (target_m true), (target_m_freeClosed true) :=
  ⟪force_at_anchor_sat_l(rowₛ[a,c,m,n,e] ,B,R,z,p,B)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ForcesBothAt / forcesBothAt_m (w χ μ ν d) in M using I :=
  ⟪∀ B R z, cond_order_sat_l(B,R,z) → ccc_sat_l(w,B,R,z) →
    ∀ p ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) →
    ∃ a c m n e, Checks(p,w,χ,μ,ν,d,a,c,m,n,e) ∧
      CheckedNotG(B,R,z,p,a,c,m,n,e) ∧ CheckedNotPr(B,R,z,p,a,c,m,n,e)⟫

/-- Read both assertions using the same five-entry environment. -/
theoremₛ checked_both_iff (Z : M.Models ZF) (B R z p a c m n e : M.Domain) :
    CheckedNotG B R z p a c m n e ∧ CheckedNotPr B R z p a c m n e ↔
      ∀ pr : Bool, Forces_d M B R z (target_m pr)
        ⟨fun i => [a,c,m,n,e].get i,fun _ => B⟩ p := by
  let row : Env M 5 := ⟨fun i => [a,c,m,n,e].get i,fun _ => B⟩
  have left : CheckedNotG B R z p a c m n e ↔
      Forces_d M B R z (target_m false) row p := by
    apply forces_env_l Z.1 _ (target_m_freeClosed false)
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (fun i => Fin.elim0 i)))))
  have right : CheckedNotPr B R z p a c m n e ↔
      Forces_d M B R z (target_m true) row p := by
    apply forces_env_l Z.1 _ (target_m_freeClosed true)
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (fun i => Fin.elim0 i)))))
  rw [left,right]
  exact ⟨fun h pr => by cases pr; exact h.1; exact h.2,fun h => ⟨h false,h true⟩⟩

theoremₛ ForcesBothAt.single {I : kpair_convention_l.Interpretation M}
    {w χ μ ν d : M.Domain} (h : ForcesBothAt I w χ μ ν d) (pr : Bool) :
    ForcesAt I pr w χ μ ν d := by
  intro B R z O hc p pb ne
  obtain_dep ⟨a,c,m,n,e,checks,left,right⟩ := h B R z O hc p pb ne
  refine ⟨a,c,m,n,e,checks,?_⟩
  cases pr
  · exact left
  exact right

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
