import Formalizations.CHBracket.RowArm

/-!
# A supported successor amalgam

The support bound is fixed once, before the transfinite recursion. Even
if a mixed name for two copies of the top would be extensionally the top,
using it without checking literal equality could enlarge the support.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}

set_predicate Within_d / withinRows_m (K p) in S :=
  ⟪∀ i s, entry_sat_l(i,s,p) → i ∈ K⟫

include Z

theoremₛ support (hw : S.IsOmega w)
    (hu : Row_supp_d pairs true w u) (hp : Row_supp_d pairs true w p)
    (hq : Row_supp_d pairs true w q) :
    ∃ K, S.CardinalLessOrEqual pairs K w ∧ Within_d (S := S) K u ∧
      Within_d (S := S) K p ∧ Within_d (S := S) K q := by
  obtain ⟨U,f,c⟩ := hu
  obtain ⟨X,g,d⟩ := hp
  obtain ⟨Y,h,e⟩ := hq
  obtainₛ D, a := ⟪X ∪ Y⟫
  obtainₛ K, b := ⟪U ∪ D⟫
  exact ⟨K,ZF.countable_union_two_l pairs zf hw c (ZF.countable_union_two_l pairs zf hw d e a) b,
    fun _ _ i => (b _).mpr (.inl ((f _).mpr ⟨_,i⟩)),
    fun _ _ i => (b _).mpr (.inr ((a _).mpr (.inl ((g _).mpr ⟨_,i⟩)))),
    fun _ _ i => (b _).mpr (.inr ((a _).mpr (.inr ((h _).mpr ⟨_,i⟩))))⟩

theoremₛ countable (hk : S.CardinalLessOrEqual pairs K w)
    (f : Within_d (S := S) K r) : Row_supp_d pairs true w r := by
  obtain ⟨C,c⟩ := coord_exists_l S zf r
  refine ⟨C,c,supp_size_subset_l pairs zf (k := true) (D := K) hk ?_⟩
  intro i hi
  obtain ⟨s,h⟩ := (c _).mp hi
  exact f i s h

theoremₛ append (h : Row_stage_d S γ B R b)
    (m : Two_step_d S B R B b A T W C H) (n : Row_repr_d S γ t C H D V)
    (hx : S.mem x D) (px : S.IsRestrictionOf pairs p x γ) :
    ∃ s, Row_append_d S γ t p s x ∧ S.mem s W ∧ Mem_force_d S B R B p s A := by
  obtain ⟨i,hi,v,s,f,g⟩ := (n.conditions _).mp hx
  obtain ⟨hs,hv,k⟩ := (two_step_mem_l m f).mp hi
  have r := h.rows _ hv.1
  have e := px.eq Z.1 (show S.IsRestrictionOf pairs v x γ from
    ⟨r.graph,row_append_prefix_l (KP.mem_irrefl_d kp γ) r g⟩)
  subst v
  exact ⟨s,g,hs,k⟩

theoremₛ successor (h : Row_stage_d S γ B R b) (o : Cond_order_d S D V D)
    (l : Row_link_d pairs γ B R D V) (next : Row_pr_next_d (M := S) γ B R b D V)
    (f : Fork B R p q u) (hx : S.mem x D) (hy : S.mem y D)
    (px : S.IsRestrictionOf pairs p x γ) (qy : S.IsRestrictionOf pairs q y γ)
    (hu : Within_d (S := S) K u) (kx : Within_d (S := S) K x) (ky : Within_d (S := S) K y) :
    ∃ r, S.mem r D ∧ S.IsRestrictionOf pairs u r γ ∧ Within_d (S := S) K r ∧
      Arm_d (S := S) D V p x r ∧ Arm_d (S := S) D V q y r := by
  obtain ⟨A,T,t,ht,_,W,C,H,hW,m,n⟩ := next
  obtain ⟨s,xs,hs,ps⟩ := append Z h m n hx px
  obtain ⟨v,yv,hv,qv⟩ := append Z h m n hy qy
  obtain ⟨z,hz,e,d,same,hzA⟩ := patch Z h.order hW m.closed f hs hv m.root ps qv
  obtain ⟨r,j⟩ := row_append_exists_l S kp γ t u z
  obtain ⟨a,i⟩ := (kp_pair_l kp).total u z
  have nz : u ≠ B := fun e => KP.mem_irrefl_d kp B (e ▸ f.root)
  have ha := (two_step_mem_l m i).mpr ⟨hz,⟨f.root,nz,h.top _ f.root⟩,hzA⟩
  have hr := (n.conditions _).mpr ⟨a,ha,u,z,i,j⟩
  have ru := h.rows _ f.root
  refine ⟨r,hr,⟨ru.graph,row_append_prefix_l (KP.mem_irrefl_d kp γ) ru j⟩,?_,
    successor_arm Z h o l m n ht f.left f.root f.le hx hr xs j e,
    successor_arm Z h o l m n ht f.right f.root f.ge hy hr yv j d⟩
  intro i z' a
  rcases (row_append_entry_l S j i z').mp a with a | ⟨ne,rfl,rfl⟩
  · exact hu _ _ a
  by_cases a : s = t
  · have vt : v ≠ t := fun b => ne ((same (a.trans b.symm)).trans a)
    exact ky _ _ ((row_append_entry_l S yv _ _).mpr (.inr ⟨vt,rfl,rfl⟩))
  · exact kx _ _ ((row_append_entry_l S xs _ _).mpr (.inr ⟨a,rfl,rfl⟩))

end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
