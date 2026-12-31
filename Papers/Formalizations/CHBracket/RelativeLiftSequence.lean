import Formalizations.CHBracket.RelativeTranspose
import Formalizations.CHBracket.RelativeCollapse

/-!
# Choosing a sequence of representatives in the ground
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

theorem seq_eq (e : Extensional S) {d f g} (u : Sequence_d S d f) (v : Sequence_d S d g)
    (t : ∀ n x, Rd_entry_d n x f → Rd_entry_d n x g) : f = g := by
  have inclusion {a b} (h : Sequence_d S d a)
      (r : ∀ i x, S.mem i d → Rd_entry_d i x a → Rd_entry_d i x b) :
      S.MemberSubset a b := by
    intro p m
    obtain ⟨i,l,x,k⟩ := h.1 p m
    obtain ⟨p',q,b'⟩ := r _ _ l ⟨p,k,m⟩
    exact kpair_unique_l S e q k ▸ b'
  apply e.eq_of_same_members
  have l : S.MemberSubset g f := by
    refine inclusion v ?_
    intro n x m h
    obtain ⟨y,k,_⟩ := u.2 _ m
    obtain ⟨z,_,b⟩ := v.2 _ m
    have eq := (b y (link.mpr (t _ _ (link.mp k)))).symm.trans (b x (link.mpr h))
    exact eq ▸ link.mp k
  exact fun p => ⟨inclusion u (fun i x _ => t i x) p,l p⟩



namespace Power
variable {W : Frame (S := S) κ} {P : Index W} (V : Power P)
variable {n : ℕ}

theorem lift_sequence {d g} (u : Sequence_d S d g) (v : Into_d S d g V.U)
    (c : OmegaClosed_d (S := S) W.U d) :
    ∃ a : W.X.Domain, Fn0_d d P.functions a.val ∧ ∀ i x, Rd_entry_d i x g →
      ∃ f : P.Rep, Rd_entry_d i (P.raw f) a.val ∧ V.value f = x := by
  have Z := W.zf
  let J := kp_pair_l W.kp
  let F := P.functions
  let π := V.π
  letₛ H := ⟪d ∪ F⟫
  obtainₛ R, _t, r := ⟪i, f ∈ H | ∃ x, Rd_entry_d(i,x,g) ∧ Rd_entry_d(f,x,π)⟫ using J
  have total (i) (m : S.mem i d) : ∃ f, S.mem f F ∧ S.PairMember J i f R := by
    obtain ⟨x,e,_⟩ := u.2 _ m
    obtain ⟨f,t,k⟩ := V.collapse.onto x (v i m x e)
    exact ⟨_,t,(r _ _).mpr ⟨(hH _).mpr (.inl m),(hH _).mpr (.inr t),x,link.mp e,k⟩⟩
  obtain ⟨a,b,t⟩ := ZFC.uniformize_l J W.zfc total
  have e := fn0_of_function_l W.kp b
  obtain ⟨s,h⟩ := sequence e
  have m := c a s fun i n f l => ((P.functions_iff _).mp (h i n f l)).1
  refine ⟨⟨_,m⟩,e,fun i x q => ?_⟩
  obtain ⟨i',n,z,b'⟩ := u.1 _ q.choose_spec.2
  have l : S.mem i d := ((J.injective q.choose_spec.1 b').1.symm ▸ n)
  obtain ⟨f,a',p⟩ := b.2.2 _ l
  obtain ⟨x',u',k'⟩ := ((r _ _).mp (t _ _ p)).2.2
  obtain ⟨v',rfl⟩ := P.realize a'
  obtain ⟨o,_,s'⟩ := u.2 _ l
  exact ⟨_,p,(V.read v' k').trans ((s' _ (link.mpr u')).symm.trans (s' _ (link.mpr q)))⟩

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
