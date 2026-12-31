import Formalizations.CHBracket.RelativeRepresentatives
import Formalizations.CHBracket.RelativeComplete

/-!
# Membership and descending comparisons on graphs

A single matrix records which coordinates see each step of a
proposed descent. For an internal descent every row is large.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

set_predicate Below_d / below_m (i f g) in S :=
  ⟪∃ x y, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,y,g) ∧ x ∈ y⟫

set_predicate Down_d / down_m (a n i) in S :=
  ⟪∃ m f g, KP.succ0_sat_l(m,n) ∧ rd_entry0_sat_l(n,f,a) ∧
    rd_entry0_sat_l(m,g,a) ∧ below_sat_l(i,g,f)⟫

namespace Index
variable {W : Frame (S := S) κ} (P : Index W)

theorem relation_exists :
    ∃ R, ∀ f g, Rd_entry_d f g R ↔ S.mem f P.functions ∧ S.mem g P.functions ∧
      P.Big (fun i => Below_d (S := S) i f g) := by
  have Z := W.zf
  let I := kp_pair_l W.kp
  let Y := P.functions
  let D := P.D
  obtainₛ R, _t, h := ⟪f, g ∈ Y | ∃ A ∈ D, ∀ i ∈ A, below_sat_l(i,f,g)⟫ using I
  exact ⟨_,h⟩

def rel := P.relation_exists.choose

theorem rel_iff (f g) : Rd_entry_d f g P.rel ↔ S.mem f P.functions ∧ S.mem g P.functions ∧
    P.Big (fun i => Below_d (S := S) i f g) := P.relation_exists.choose_spec f g

theorem compare {w a} (h : S.IsOmega w) (c : P.Meets w)
    (u : Fn0_d w P.functions a) (t : Wf_desc_d P.rel a) :
    ∃ i, S.mem i P.I ∧ ∀ n m f g, S.SuccessorOf m n → Rd_entry_d n f a → Rd_entry_d m g a →
      Below_d (S := S) i g f := by
  have Z := W.zf
  have K := W.kp
  let I := kp_pair_l K
  let D := P.I
  letₛ H := ⟪w ∪ D⟫
  obtainₛ R, _t, r := ⟪n, i ∈ H | down_sat_l(a,n,i)⟫ using I
  have b (n) (k : S.mem n w) : P.Big (fun i => Rd_entry_d n i R) := by
    obtain ⟨m,q,l⟩ := h.1.2 n k
    obtain ⟨f,_,e⟩ := u.2.1 n k
    obtain ⟨g,_,d⟩ := u.2.1 m l
    exact P.mono (((P.rel_iff _ _).mp (t _ _ _ _ q e d)).2.2) fun i v p =>
      (r _ _).mpr ⟨(hH _).mpr (.inl k),(hH _).mpr (.inr v),m,f,g,q,e,d,p⟩
  obtain ⟨i,v,z⟩ := c R b
  refine ⟨i,v,fun n m f g q e d => ?_⟩
  obtain ⟨m',f',g',s,j,k,p⟩ := ((r _ _).mp (z n (u.bound_l e).1)).2.2
  obtain rfl := Structure.SuccessorOf.eq W.zfc.1 s q
  have a' := (fn0_function_l K u).1.2
  obtain rfl := a' _ _ _ j e
  obtain rfl := a' _ _ _ k d
  exact p

end Index
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
