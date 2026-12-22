import Formalizations.UniversalNull.BandSum

/-! Convert a uniform finite digit error into the existing exact
three-real sum predicate. The unit ceiling must be checked separately. -/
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

theorem exact_bound {a b c d : Mesh Z hw} {F G : Mesh Z hw → Mesh Z hw}
    (left : ∀ p, a*p ≤ (F p + d)*c)
    (right : ∀ p, G p*c ≤ b*p) (e : Mesh Z hw) (le : ∀ p, F p ≤ G p+e) : a ≤ b := by
  apply remove_error ((e+d)*c)
  intro p
  calc
    _ ≤ _ := left p
    _ ≤ (G p+e+d)*c := mul_le_mul_of_nonneg_right (add_le_add_left (le p) d) c.nonneg
    _ = G p*c+(e+d)*c := by rw [add_assoc,add_mul]
    _ ≤ _ := add_le_add_left (right p) _

theorem pair_coherent (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s)
    (n p : Mesh Z hw) : (digit hr n + digit hs n)*p ≤
      (digit hr p + digit hs p + (1+1))*n := by
  rw [add_mul,add_add_add_comm,add_mul]
  exact add_le_add (coherent hr n p) (coherent hs n p)

theorem real_sum (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s)
    (ht : UnitReal_d pairs w t) (e : Mesh Z hw)
    (err : ∀ p, Near (digit hr p + digit hs p) (digit ht p) e) :
    RealSum_d pairs w r s t := by
  intro m i j k mi mj mk
  let n : Mesh Z hw := ⟨m,hr.1.input_mem_of_pairMember mi⟩
  rw [← digit_at hr (n := n) mi,← digit_at hs (n := n) mj,← digit_at ht (n := n) mk]
  change ∃ D X Y W, Finite_d pairs w D ∧ (∃ d, M.mem d D) ∧ M.MemberSubset W D ∧
    (∀ a, M.mem a W ↔ M.mem a X ∨ M.mem a Y) ∧ (∀ a, M.mem a X → ¬ M.mem a Y) ∧
    Band_d pairs n.val (digit hr n).val D X ∧ Band_d pairs n.val (digit hs n).val D Y ∧
    Band_d pairs n.val (digit ht n).val D W
  rcases n.nonneg.eq_or_lt with h0|pos
  · have zero {v} (hv : UnitReal_d pairs w v) :
        Band_d pairs n.val (digit hv n).val (1 : Mesh Z hw).val (0 : Mesh Z hw).val := by
      apply (within_iff n _ (1 : Mesh Z hw).small (0 : Mesh Z hw).small
        (part_le (nonneg _))).mpr
      have eq := le_antisymm (le_trans (digit_le hv n) h0.ge) (nonneg _)
      rw [eq,← h0,zero_mul,zero_mul]
      exact ⟨le_rfl,le_rfl,nonneg _⟩
    exact ⟨_,_,_,_,(1 : Mesh Z hw).small,(pos_iff _).mp one_pos,part_le (nonneg _),
      fun _ => ⟨Or.inl,fun h => h.elim id id⟩,fun a h => (empty a h).elim,zero hr,zero hs,zero ht⟩
  apply band_sum pos (digit_le hr n) (digit_le hs n) (digit_le ht n)
  · exact exact_bound (c := n) (d := 1+1) (F := fun p => digit hr p + digit hs p) (G := id) (pair_coherent hr hs n)
      (fun p => le_of_eq (mul_comm p n)) e
      (fun p => le_trans (err p).1 (add_le_add_left (digit_le ht p) _))
  · exact exact_bound (c := n) (d := 1+1) (F := fun p => digit hr p + digit hs p) (G := digit ht)
      (pair_coherent hr hs n) (fun p => coherent ht p n) e (fun p => (err p).1)
  exact exact_bound (c := n) (d := 1) (F := digit ht) (G := fun p => digit hr p + digit hs p) (coherent ht n)
    (fun p => by rw [add_mul,add_mul]; exact add_le_add (coherent hr p n) (coherent hs p n))
    e (fun p => (err p).2)

end Mesh
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
