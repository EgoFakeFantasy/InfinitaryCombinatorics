import Formalizations.CHBracket.RelativeMembership

/-!
# Internal well-foundedness of both ultrapowers

At the simultaneous coordinate the set of entries along a descending
sequence would have no membership-minimal element. All sets and
sequences in this argument are those of the ambient structure.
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

namespace Index
variable {W : Frame (S := S) κ} (P : Index W)

theorem entries {f} (m : S.mem f P.functions) : Fn0_d P.I W.U f :=
  ((P.functions_iff _).mp m).2

theorem unique {f i x y} (m : S.mem f P.functions)
    (e : Rd_entry_d i x f) (d : Rd_entry_d i y f) : x = y :=
  (fn0_function_l W.kp (P.entries m)).1.2 i x y e d

theorem wf {w} (h : S.IsOmega w) (c : P.Meets w) : Wf_rel_d P.functions P.rel := by
  have Z := W.zf
  refine wf_of_no_desc_l Z (ZFC.dc_l _ W.zfc h) ?_
  intro a u t
  obtain ⟨i,m,r⟩ := P.compare h c u t
  let X := W.U
  obtainₛ A, b := ⟪x ∈ X | ∃ n f, Rd_entry_d(n,f,a) ∧ Rd_entry_d(i,x,f)⟫
  obtain ⟨n,_,k⟩ := h.1.1
  obtain ⟨f,v,e⟩ := u.2.1 _ k
  obtain ⟨x,l,d⟩ := (P.entries v).2.1 _ m
  obtain ⟨y,q,no⟩ := KP.mem_minimal_exists_d W.kp ⟨_,(b x).mpr ⟨l,n,f,e,d⟩⟩
  obtain ⟨j,g,s,z⟩ := ((b _).mp q).2
  obtain ⟨j',p,o⟩ := h.1.2 j (u.bound_l s).1
  obtain ⟨g',v',e'⟩ := u.2.1 _ o
  obtain ⟨x',y',d',z',m'⟩ := r _ _ _ _ p s e'
  have eq := P.unique (u.bound_l s).2 z' z
  exact no x' ((b _).mpr ⟨((P.entries v').bound_l d').2,j',g',e',d'⟩) (eq ▸ m')

end Index

theorem Frame.both_wf (W : Frame (S := S) κ) {w}
    (h : S.IsOmega w) (c : OmegaClosed_d (S := S) W.U w) :
    Wf_rel_d W.single.functions W.single.rel ∧ Wf_rel_d W.double.functions W.double.rel :=
  ⟨W.single.wf h (W.single_meets h c),W.double.wf h (W.double_meets h c)⟩

end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
