import Formalizations.UniversalNull.GridSum

/-! Pairwise intersection of rational bands can be checked by
cross-multiplication, including the vacuous mesh of size zero. -/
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

theorem part_le {k n : Mesh Z hw} (le : k ≤ n) : M.MemberSubset k.val n.val := by
  rcases (le_iff_mem_eq k n).mp le with l|rfl
  · exact n.cardinal.1.transitive.memberSubset l
  exact fun _ h => h

theorem lower_witness {n k m l : Mesh Z hw} (pos : 0 < n)
    (kn : k ≤ n) (lm : l ≤ m) (low : l*n ≤ k*m) (high : k*m ≤ (l+1)*n) :
    ∃ D X, Finite_d pairs w D ∧ (∃ j, M.mem j D) ∧ M.MemberSubset X D ∧
      Band_d pairs n.val k.val D X ∧ Band_d pairs m.val l.val D X := by
  have sub := part_le kn
  refine ⟨_,_,n.small,(pos_iff _).mp pos,sub,(within_iff n k n.small k.small sub).mpr ?_,
    (within_iff m l n.small k.small sub).mpr ?_⟩
  · rw [size_self,size_self,mul_comm n]
    exact ⟨kn,le_rfl,mul_le_mul_of_nonneg_right (grows _ one_pos).le pos.le⟩
  rw [size_self,size_self,mul_comm m]
  exact ⟨lm,low,high⟩

theorem overlap {n k m l : Mesh Z hw} (kn : k ≤ n) (lm : l ≤ m)
    (a : k*m ≤ (l+1)*n) (b : l*n ≤ (k+1)*m) :
    ∃ D X, Finite_d pairs w D ∧ (∃ j, M.mem j D) ∧ M.MemberSubset X D ∧
      Band_d pairs n.val k.val D X ∧ Band_d pairs m.val l.val D X := by
  have swap (p : 0 < m) (h : k*m ≤ l*n) : ∃ D X, Finite_d pairs w D ∧ (∃ j, M.mem j D) ∧ M.MemberSubset X D ∧
      Band_d pairs n.val k.val D X ∧ Band_d pairs m.val l.val D X := by
    obtain ⟨D,X,fd,inh,sub,h₁,h₂⟩ := lower_witness p lm kn h b
    exact (show ∃ D X, Finite_d pairs w D ∧ (∃ j, M.mem j D) ∧ M.MemberSubset X D ∧
      Band_d pairs n.val k.val D X ∧ Band_d pairs m.val l.val D X from
        ⟨D,X,fd,inh,sub,h₂,h₁⟩)
  rcases n.nonneg.eq_or_lt with en | hn
  · subst n
    have ek := le_antisymm kn k.nonneg
    subst k
    rcases m.nonneg.eq_or_lt with em | hm
    · subst m
      have el := le_antisymm lm l.nonneg
      subst l
      have zero : Band_d pairs (0 : Mesh Z hw).val (0 : Mesh Z hw).val
          (1 : Mesh Z hw).val (0 : Mesh Z hw).val := by
        apply (within_iff 0 0 (1 : Mesh Z hw).small (0 : Mesh Z hw).small
          (part_le (nonneg _))).mpr
        simp only [zero_mul,zero_add,one_mul]
        exact ⟨le_rfl,le_rfl,nonneg _⟩
      exact ⟨_,_,(1 : Mesh Z hw).small,(pos_iff _).mp one_pos,part_le (nonneg _),zero,zero⟩
    exact swap hm (by rw [zero_mul,mul_zero])
  rcases m.nonneg.eq_or_lt with em|hm
  · subst m
    have el := le_antisymm lm l.nonneg
    subst l
    exact lower_witness hn kn (le_refl 0) (by rw [zero_mul,mul_zero]) a
  exact (le_total (l*n) (k*m)).elim (fun le => lower_witness hn kn lm le a) (swap hm)

theorem real_of_bounds (Z : M.Models ZFC) (hw : M.IsOmega w) (fr : fn r w w)
    (bound : ∀ n k : Mesh Z hw, ent n.val k.val r → k ≤ n)
    (sep : ∀ n k m l : Mesh Z hw, ent n.val k.val r → ent m.val l.val r → k*m ≤ (l+1)*n) :
    UnitReal_d pairs w r := by
  refine ⟨fr,?_⟩
  intro n k m l nk ml
  let a : Mesh Z hw := ⟨n,fr.input_mem_of_pairMember nk⟩
  let b : Mesh Z hw := ⟨k,fr.output_mem_of_pairMember nk⟩
  let c : Mesh Z hw := ⟨m,fr.input_mem_of_pairMember ml⟩
  let d : Mesh Z hw := ⟨l,fr.output_mem_of_pairMember ml⟩
  exact overlap (bound a b nk) (bound c d ml) (sep a b c d nk ml) (sep c d a b ml nk)

end Mesh
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
