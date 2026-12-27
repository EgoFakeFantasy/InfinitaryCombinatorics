import Formalizations.CHBracket.RowMix

/-!
# Lifting a branch through a successor row

A splice with the old branch prefix has the mixed last name. The
representation of the actual two-step order turns forced equality into
both inequalities of rows. Composing with the previous prefix decision
then recovers the branch over the original, earlier cut.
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

include Z in
theoremₛ compose
    (l : Row_link_d pairs γ B R D V) (o : Cond_order_d S D V D)
    (ha : S.mem a B) (hp : S.mem p B) (hr : S.mem r D)
    (ur : S.IsRestrictionOf pairs u r γ) (k : Arm_d (S := S) B R a p u)
    (h : Arm_d (S := S) D V p x r) : Arm_d (S := S) D V a x r := by
  refine ⟨h.1,?_⟩
  intro y hy yr ya
  obtain ⟨v,hv,vy⟩ := l.restrict _ hy
  have va := l.mono y a v a hy (l.mem _ ha) vy
    ⟨(l.rows _ ha).graph,fun i t => ⟨fun g => ⟨(l.rows _ ha).domain i t g,g⟩,And.right⟩⟩ ya
  have vp := k.2 _ hv (l.mono _ _ _ _ hy hr vy ur yr) va
  exact h.2 _ hy yr (o.trans _ _ _ hy (l.mem _ hv) (l.mem _ hp) (l.below _ _ hy vy)
    ((l.order _ _ hv hp).mpr vp))

include Z

theoremₛ equivalent (h : Row_stage_d S γ B R b) (o : Cond_order_d S D V D)
    (m : Two_step_d S B R B b A T W C H) (n : Row_repr_d S γ t C H D V)
    (ht : Name_d S B T) (hp : S.mem p B) (hx : S.mem x D) (hy : S.mem y D)
    (f : Row_append_d S γ t p s x) (g : Row_append_d S γ t p z y)
    (e : Eq_force_d S B R B p z s) : Entry_d S x y V ∧ Entry_d S y x V := by
  obtain ⟨hs,_,i,hi,pi⟩ := row_repr_decode_l zf h m n hx hp f
  obtain ⟨hz,_,j,hj,pj⟩ := row_repr_decode_l zf h m n hy hp g
  have ns : Name_d S B s := ⟨W,hs,m.closed⟩
  have nz : Name_d S B z := ⟨W,hz,m.closed⟩
  have no : p ≠ B := fun eq => KP.mem_irrefl_d kp B (eq ▸ hp)
  have u := row_repr_order_l zf m h.rows n o
  have r := (two_step_le_l m hi hi pi pi).mp (u.refl _ hi)
  have ss := eq_force_refl_l h.order zf hp ns
  have sz := eq_force_symm_l zf nz ns e
  have xy := (rel_force_congr_l h.order zf ht ns ns ns nz hp no ss sz).mp r.2
  have yx := (rel_force_congr_l h.order zf ht ns ns nz ns hp no sz ss).mp r.2
  have a : Row_code_d S γ t i x := ⟨p,s,pi,f⟩
  have c : Row_code_d S γ t j y := ⟨p,z,pj,g⟩
  exact ⟨(n.relation x y).mpr ⟨i,j,hi,hj,a,c,(two_step_le_l m hi hj pi pj).mpr ⟨r.1,xy⟩⟩,
    (n.relation y x).mpr ⟨j,i,hj,hi,c,a,(two_step_le_l m hj hi pj pi).mpr ⟨r.1,yx⟩⟩⟩

theoremₛ successor_arm (h : Row_stage_d S γ B R b) (o : Cond_order_d S D V D)
    (l : Row_link_d pairs γ B R D V)
    (m : Two_step_d S B R B b A T W C H) (n : Row_repr_d S γ t C H D V)
    (ht : Name_d S B T) (hp : S.mem p B) (hu : S.mem u B) (pu : Entry_d S p u R)
    (hx : S.mem x D) (hr : S.mem r D) (f : Row_append_d S γ t p s x)
    (g : Row_append_d S γ t u z r) (e : Eq_force_d S B R B p z s) :
    Arm_d (S := S) D V p x r := by
  obtain ⟨y,j⟩ := row_append_exists_l S kp γ t p z
  have no := KP.mem_irrefl_d kp γ
  have v : S.IsRestrictionOf pairs u r γ :=
    ⟨(h.rows _ hu).graph,row_append_prefix_l no (h.rows _ hu) g⟩
  have a := row_append_splice_l Z.1 no (h.rows _ hu) g j
  obtain ⟨hy,yr,_⟩ := l.splice _ _ _ _ hr v hp pu a
  obtain ⟨xy,yx⟩ := equivalent Z h o m n ht hp hx hy f j e
  exact ⟨o.trans _ _ _ hx hy hr xy yr,fun _ hw wr wp =>
    o.trans _ _ _ hw hy hx (l.splice_glb _ _ _ _ _ hr v hp pu a hw wr wp) yx⟩

end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
