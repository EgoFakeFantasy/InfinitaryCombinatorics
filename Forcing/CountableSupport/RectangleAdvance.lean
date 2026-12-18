import RectangleSystem

/-! Advancing old rectangles and finding new ones at successor columns. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
theoremₛ later (hw : M.IsOmega w) (sys : Row_system_d pairs δ F G b)
    (fs : Row_system_supp_d pairs false w F) (lim : M.IsLimitOrdinal γ)
    (hi : M.mem i γ) (hb : ent γ B F) (hr : ent γ R G) (hp : M.mem p B) :
    ∃ j B' R', M.mem j γ ∧ M.mem i j ∧ ent j B' F ∧ ent j R' G ∧ M.mem p B' := by
  obtain_dep ⟨k,E,I,hk,he,ht,pe⟩ := earlier Z hw sys fs lim hb hr hp
  obtain_dep ⟨j,hj,ij⟩ := lim.2.2 i hi
  rcases Structure.IsOrdinal.trichotomy Z.1 (lim.1.mem hk) (lim.1.mem hj)
    (KP.difference_exists_d kp) (KP.intersection_exists_d kp k j) with eq | lt | gt
  · exact ⟨k,E,I,hk,(eq i).mpr ij,he,ht,pe⟩
  · obtain_dep ⟨D,V,hd,hv⟩ := prefix_rows Z sys hb hj
    exact ⟨j,D,V,hj,ij,hd,hv,(sys.links k j E I D V he ht hd hv
      ((lim.1.mem hj).transitive.memberSubset lt)).mem p pe⟩
  exact ⟨k,E,I,hk,(lim.1.mem hk).transitive j gt i ij,he,ht,pe⟩

variable (tr : Fork pairs w b δ F G H K F' G')
include tr

theoremₛ keep_step (hj : M.mem j δ) (succ : M.SuccessorOf j i)
    (ih : Holds_d M F G H K F' G' x p q i) : Holds_d M F G H K F' G' x p q j := by
  intro B' R' C' J' D' V' hb' hr' hc' ht' hd' hv'
  have lt := succ.predecessor_mem
  have hi := tr.upper.conditions.1.transitive j hj i lt
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z tr.left hb' lt
  obtain_dep ⟨C,J,hc,ht⟩ := prefix_rows Z tr.right hc' lt
  obtain_dep ⟨D,V,hd,hv⟩ := prefix_rows Z tr.upper hd' lt
  have le : M.MemberSubset i j := fun _ h => (succ _).mpr (.inl h)
  have a := tr.left.links i j B R B' R' hb hr hb' hr' le
  have c := tr.right.links i j C J C' J' hc ht hc' ht' le
  have d := tr.upper.links i j D V D' V' hd hv hd' hv' le
  have O := (tr.upper.stages j D' V' hd' hv').order
  have l := tr.side i hi B R D V hb hr hd hv
  have r := tr.other i hi C J D V hc ht hd hv
  have l' := tr.side j hj B' R' D' V' hb' hr' hd' hv'
  have r' := tr.other j hj C' J' D' V' hc' ht' hd' hv'
  have prev := ih B R C J D V hb hr hc ht hd hv
  rcases tr.step i j hj succ B R C J D V B' R' C' J' D' V'
    hb hr hc ht hd hv hb' hr' hc' ht' hd' hv' with
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
  · exact keep_left Z a d O l'.1 r.1 prev
  · exact keep_left Z a d O l'.1 r.1 prev
  exact flip_rect (keep_left Z c d O r'.1 l.1 (flip_rect prev))

theoremₛ apart_step (hj : M.mem j δ) (succ : M.SuccessorOf j i)
    (ih : Joint_d M F G H K F' G' i) : Joint_d M F G H K F' G' j := by
  intro B' R' C' J' D' V' hb' hr' hc' ht' hd' hv'
  have lt := succ.predecessor_mem
  have hi := tr.upper.conditions.1.transitive j hj i lt
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z tr.left hb' lt
  obtain_dep ⟨C,J,hc,ht⟩ := prefix_rows Z tr.right hc' lt
  obtain_dep ⟨D,V,hd,hv⟩ := prefix_rows Z tr.upper hd' lt
  have le : M.MemberSubset i j := fun _ h => (succ _).mpr (.inl h)
  have a := tr.left.links i j B R B' R' hb hr hb' hr' le
  have c := tr.right.links i j C J C' J' hc ht hc' ht' le
  have d := tr.upper.links i j D V D' V' hd hv hd' hv' le
  have O := (tr.upper.stages j D' V' hd' hv').order
  have l := tr.side i hi B R D V hb hr hd hv
  have r := tr.other i hi C J D V hc ht hd hv
  have l' := tr.side j hj B' R' D' V' hb' hr' hd' hv'
  have r' := tr.other j hj C' J' D' V' hc' ht' hd' hv'
  have prev := ih B R C J D V hb hr hc ht hd hv
  rcases tr.step i j hj succ B R C J D V B' R' C' J' D' V'
    hb hr hc ht hd hv hb' hr' hc' ht' hd' hv' with
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,A,T,t,law,named,next⟩ | ⟨rfl,rfl,A,T,t,law,named,next⟩
  · intro x hx
    obtain_dep ⟨y,hy,cut'⟩ := d.restrict x hx
    obtain_dep ⟨p,q,red⟩ := prev y hy
    refine ⟨p,q,hx,red.2.1,red.2.2.1,?_⟩
    intro u hu up v hv' vq
    obtain_dep ⟨z,hz,zy,zu,zv⟩ := red.2.2.2 u hu up v hv' vq
    obtain_dep ⟨f,splice⟩ := row_splice_exists_l M zf i z x
    obtain ⟨hf,fx,fz⟩ := d.splice x y z f hx cut' hz zy splice
    have under e (he : M.mem e D) (ze : ent z e V) :=
      O.trans f z e hf (d.mem _ hz) (d.mem _ he) fz ((d.order _ _ hz he).mpr ze)
    exact ⟨f,hf,fx,under u (l.1 _ hu) zu,under v (r.1 _ hv') zv⟩
  · exact append_rect Z (tr.left.stages i _ _ hb hr) (tr.upper.stages i D V hd hv)
      (tr.right.stages i _ _ hc ht).order O l r.1 l' a d law named next prev
  exact flip_apart (append_rect Z (tr.right.stages i _ _ hc ht) (tr.upper.stages i D V hd hv)
    (tr.left.stages i _ _ hb hr).order O r l.1 r' c d law named next (flip_apart prev))

end Matrix
end InfinitaryCombinatorics.CountableSupport
