import Formalizations.CHBracket.UpdateTable
import Formalizations.CHBracket.FamilyTables

/-!
# Changing the base of a lifted condition

Replacement is a ground operation on three represented inputs. In
particular its table does not need the lifted condition itself as
an extra parameter.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Family Plan

variable {r : M.Star} {a : P κ}

theorem plain_sub (h : a ≤ r.base) :
    M.joined (M.plain a) ≤ M.joined (M.plain r.base) :=
  (M.joined_link _).mono (M.joined_link _) (Family.below_pair.mpr h)

theorem plain_pull (h : a ≤ r.base) (x y) :
    pull (M.plain_sub h) (M.weave x y) = M.weave (pull h x) y := by
  apply (M.joined (M.plain r.base)).chart.inj
  rw [apply_pull,(M.joined_link _).output,(M.joined_link _).output]
  change M.weave (a.f x) y = M.weave (r.base.f (pull h x)) y
  rw [apply_pull]

theorem new_unused (i : M.Later) (ν) : (i.val,ν) ∉ (M.joined (M.plain a)).dom := by
  rw [(M.joined_link _).laterDom default]
  exact notMem_empty _

theorem joint_update (h : a ≤ r.base) :
    Updates (M.joined r) (M.joined (M.plain r.base)) (M.joined (M.plain a))
      (M.joined (r.rebase h)) where
  le := M.plain_sub h
  supp := by
    ext j
    rw [mem_union]
    rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [(M.joined_link _).old,(M.joined_link _).old,(M.joined_link _).old]
      exact ⟨Or.inr,fun d => d.elim (fun k => Extends.supp h k) id⟩
    rw [(M.joined_link _).later default,(M.joined_link _).later default,
      (M.joined_link _).later default,Family.rebase_tail,r.supp _ default]
    exact ⟨Or.inl,fun d => d.elim id fun k => k.elim⟩
  dom := by
    ext ⟨j,ν⟩
    rw [mem_union]
    rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [(M.joined_link _).oldDom,(M.joined_link _).oldDom,(M.joined_link _).oldDom]
      exact ⟨Or.inr,fun d => d.elim (fun k => Extends.dom h k) id⟩
    rw [(M.joined_link _).laterDom default,(M.joined_link _).laterDom default,
      (M.joined_link _).laterDom default,Family.rebase_tail,r.dom _ default]
    exact ⟨Or.inl,fun d => d.elim id fun k => k.elim⟩
  out z := by
    rw [← M.weave_parts z,M.plain_pull h,(M.joined_link _).output,(M.joined_link _).output,
      Family.rebase_tail,Family.rebase_base,apply_pull]
  pay j ν z := by
    rw [← M.weave_parts z,M.plain_pull h]
    rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
    · by_cases k : (M.diag i,ν) ∈ (M.joined (M.plain a)).dom
      · rw [ite_eq_left k]
        apply Chip.ext
        rw [(M.joined_link _).oldPay,(M.joined_link _).oldPay]
        rfl
      have na : (i,ν) ∉ a.dom := fun z => k (((M.joined_link (M.plain a)).oldDom i ν).mpr z)
      rw [ite_eq_right k]
      apply Chip.ext
      rw [(M.joined_link _).oldPay,(M.joined_link _).oldPay,Family.rebase_base,
        a.unused _ _ na,r.base.unused _ _ (fun d => na (Extends.dom h d))]
    rw [ite_eq_right (M.new_unused i ν),(M.joined_link _).laterPay,
      (M.joined_link _).laterPay,Family.rebase_tail]

variable [M.Prepared]

theorem sample_update (h : a ≤ r.base) :
    M.sample (r.rebase h) =ᶠ[M.U] fun j => updateAt (M.sample r j) r.base a := by
  obtain ⟨A,ca,u⟩ := M.sample_rep r
  obtain ⟨B,cb,v⟩ := (M.sample_rep _).congr (M.on_constants r.base)
  obtain ⟨C,cc,w⟩ := (M.sample_rep _).congr (M.on_constants a)
  obtain ⟨D,cd,x⟩ := M.sample_rep (r.rebase h)
  have big := M.component_place ((ca.union cb).union (cc.union cd))
  filter_upwards [u,v,w,x,big] with i p q t s place
  exact ((M.joint_update h).move
    (p.enlarge (subset_union_left.trans subset_union_left) place)
    (q.enlarge (subset_union_right.trans subset_union_left) place)
    (t.enlarge (subset_union_left.trans subset_union_right) place)
    (s.enlarge (subset_union_right.trans subset_union_right) place)).result.symm

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
