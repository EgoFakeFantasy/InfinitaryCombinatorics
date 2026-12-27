import Formalizations.MeetingMADNegativeInner.NativeDyadicInflate
import Formalizations.MeetingMADNegativeInner.RichInsert

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

/-- Combine cardinal injections on two literal disjoint pieces by gluing
their actual ranges. Both target pieces must be disjoint. -/
theoremₛ cardinal_disjoint_pieces {A B S C D H : M.Domain}
    (source : ∀ x, M.mem x S ↔ M.mem x A ∨ M.mem x B)
    (sd : ∀ x, M.mem x A → ¬ M.mem x B)
    (ac : M.CardinalLessOrEqual pairs A C) (bd : M.CardinalLessOrEqual pairs B D)
    (ch : M.MemberSubset C H) (dh : M.MemberSubset D H)
    (td : ∀ x, M.mem x C → ¬ M.mem x D) : M.CardinalLessOrEqual pairs S H := by
  obtain_dep ⟨f,hf⟩ := ac
  obtain_dep ⟨g,hg⟩ := bd
  obtain_dep ⟨C',ran⟩ := ZF.exists_range_of_setFunction zf pairs hf.1.1 hf.1.2.1
  obtain_dep ⟨D',ran'⟩ := ZF.exists_range_of_setFunction zf pairs hg.1.1 hg.1.2.1
  have Csub : M.MemberSubset C' C := fun x hx =>
    ((ran x).mp hx).elim (fun _ h => hf.1.output_mem_of_pairMember h)
  have Dsub : M.MemberSubset D' D := fun x hx =>
    ((ran' x).mp hx).elim (fun _ h => hg.1.output_mem_of_pairMember h)
  have eq0 : M.Equinumerous pairs A C' := by
    refine ⟨f,⟨⟨⟨hf.1.1,hf.1.2.1,?_⟩,hf.2⟩,?_⟩⟩
    · intro x hx
      obtain_dep ⟨y,_,xy⟩ := hf.1.2.2 x hx
      exact ⟨y,(ran y).mpr ⟨x,xy⟩,xy⟩
    · intro y hy
      obtain_dep ⟨x,xy⟩ := (ran y).mp hy
      exact ⟨x,hf.1.input_mem_of_pairMember xy,xy⟩
  have eq1 : M.Equinumerous pairs B D' := by
    refine ⟨g,⟨⟨⟨hg.1.1,hg.1.2.1,?_⟩,hg.2⟩,?_⟩⟩
    · intro x hx
      obtain_dep ⟨y,_,xy⟩ := hg.1.2.2 x hx
      exact ⟨y,(ran' y).mpr ⟨x,xy⟩,xy⟩
    · intro y hy
      obtain_dep ⟨x,xy⟩ := (ran' y).mp hy
      exact ⟨x,hg.1.input_mem_of_pairMember xy,xy⟩
  obtain_dep ⟨V,un⟩ := KP.exists_unionOfTwo kp C' D'
  obtain_dep ⟨k,hk⟩ := equinumerous_disjoint_union Z eq0 eq1 source un sd
    (fun x hx hy => td x (Csub x hx) (Dsub x hy))
  exact CantorMass.trans Z ⟨k,hk.1⟩ (CantorMass.inc Z (fun x hx =>
    ((un x).mp hx).elim (fun h => ch x (Csub x h)) (fun h => dh x (Dsub x h))))

/-- Transport a scaled early numerator lower bound to any later
denominator: old bits are split and new bits independently inflate
the numerator tokens. -/
theoremₛ scaled_inflate {w f a b d Pa Pb J X E A H : M.Domain}
    (hw : M.IsOmega w) (ha : M.mem a w) (hb : M.mem b w) (sub : M.MemberSubset a b)
    (pa : M.IsPowerSetOf Pa a) (pb : M.IsPowerSetOf Pb b)
    (code : DyadicMassCode_d M f a X) (early : DyadicEarlyCode_d M f a b E)
    (paD : M.IsCartesianProduct pairs A d Pa) (px : M.IsCartesianProduct pairs H J X)
    (h : M.CardinalLessOrEqual pairs A H) :
    ∃ B G, M.IsCartesianProduct pairs B d Pb ∧ M.IsCartesianProduct pairs G J E ∧
      M.CardinalLessOrEqual pairs B G := by
  obtainₛ T,tail := ⟪x ∈ b | x ∉ a⟫
  obtain_dep ⟨Pt,pt⟩ := ZF.exists_powerSet zf T
  obtain_dep ⟨Psplit,psplit⟩ := ZF.exists_cartesianProduct zf pairs Pa Pt
  obtain_dep ⟨Xsplit,xsplit⟩ := ZF.exists_cartesianProduct zf pairs X Pt
  have hps := power_split_injection Z sub tail pa pb pt psplit
  have hxs := token_inflate_injection Z hw ha hb sub tail pt code early xsplit
  obtain_dep ⟨B,bD⟩ := ZF.exists_cartesianProduct zf pairs d Pb
  obtain_dep ⟨B2,b2⟩ := ZF.exists_cartesianProduct zf pairs d Psplit
  obtain_dep ⟨B3,b3⟩ := ZF.exists_cartesianProduct zf pairs A Pt
  obtain_dep ⟨H2,h2⟩ := ZF.exists_cartesianProduct zf pairs H Pt
  obtain_dep ⟨H3,h3⟩ := ZF.exists_cartesianProduct zf pairs J Xsplit
  obtain_dep ⟨G,gD⟩ := ZF.exists_cartesianProduct zf pairs J E
  refine ⟨B,G,bD,gD,?_⟩
  exact CantorMass.trans Z (CantorMass.product Z bD b2 (CantorMass.refl Z d) hps)
    (CantorMass.trans Z (CantorMass.unassoc Z paD b3 psplit b2)
      (CantorMass.trans Z (CantorMass.product Z b3 h2 h (CantorMass.refl Z Pt))
        (CantorMass.trans Z (CantorMass.assoc Z px h2 xsplit h3)
          (CantorMass.product Z h3 gD (CantorMass.refl Z J) hxs))))

/-- An actual successor-product last slice carries exactly one
denominator. We only need the injection direction. -/
theoremₛ last_slice_le {d s P S B : M.Domain}
    (_hs : M.SuccessorOf s d) (prod : M.IsCartesianProduct pairs S s P)
    (law : ∀ p, M.mem p B ↔ M.mem p S ∧ ∃ x, KPair_d M p d x) :
    M.CardinalLessOrEqual pairs B P := by
  obtainₛ g,fg,read := ⟪p ∈ B ↦ x ∈ P | kpair_sat_l(p,d,x)⟫ using pairs
  case unique => exact fun _ _ _ _ px py => (kpair_injective_l M px py).2
  case bound =>
    intro p x hp px
    obtain_dep ⟨i,_,y,hy,iy⟩ := (prod p).mp ((law p).mp hp).1
    exact (kpair_injective_l M iy px).2 ▸ hy
  refine ⟨g,fg,?_⟩
  intro p p' x px p'x
  exact kpair_unique_l M Z.1 ((read p x).mp px).2 ((read p' x).mp p'x).2

/-- Adding one denominator to the scaled early lower bound increases
the actual integer coefficient by one. -/
theoremₛ scaled_successor_add {d s P J X E R A H G : M.Domain}
    (kp' : M.SuccessorOf s d)
    (code : ∀ p, M.mem p X ↔ M.mem p E ∨ M.mem p R)
    (ed : ∀ p, M.mem p E → ¬ M.mem p R)
    (prodA : M.IsCartesianProduct pairs A d P)
    (prodH : M.IsCartesianProduct pairs H J E)
    (prodG : M.IsCartesianProduct pairs G J R)
    (old : M.CardinalLessOrEqual pairs A H)
    (new : M.CardinalLessOrEqual pairs P G) :
    ∃ B V, M.IsCartesianProduct pairs B s P ∧ M.IsCartesianProduct pairs V J X ∧
      M.CardinalLessOrEqual pairs B V := by
  obtain_dep ⟨B,prodB⟩ := ZF.exists_cartesianProduct zf pairs s P
  obtain_dep ⟨V,prodV⟩ := ZF.exists_cartesianProduct zf pairs J X
  obtainₛ C,cut := ⟪p ∈ B | ∃ x, kpair_sat_l(p,d,x)⟫
  have src p : M.mem p B ↔ M.mem p A ∨ M.mem p C := by
    constructor
    · intro hp
      obtain_dep ⟨i,hi,x,hx,ix⟩ := (prodB p).mp hp
      rcases (kp' i).mp hi with id | eq
      · exact .inl ((prodA p).mpr ⟨i,id,x,hx,ix⟩)
      · have ee := Z.1.eq_of_same_members i d eq
        exact .inr ((cut p).mpr ⟨hp,x,ee ▸ ix⟩)
    · rintro (ha | hc)
      · obtain_dep ⟨i,hi,x,hx,ix⟩ := (prodA p).mp ha
        exact (prodB p).mpr ⟨i,(kp' i).mpr (.inl hi),x,hx,ix⟩
      · exact ((cut p).mp hc).1
  have dissrc : ∀ p, M.mem p A → ¬ M.mem p C := by
    intro p ha hc
    obtain_dep ⟨i,hi,x,hx,ix⟩ := (prodA p).mp ha
    obtain_dep ⟨y,dy⟩ := ((cut p).mp hc).2
    have e := (kpair_injective_l M ix dy).1
    exact KP.mem_irrefl_d kp d (e ▸ hi)
  have hC : M.CardinalLessOrEqual pairs C G :=
    CantorMass.trans Z (last_slice_le Z kp' prodB cut) new
  have Hv : M.MemberSubset H V := fun p hp => by
    obtain_dep ⟨i,hi,x,hx,ix⟩ := (prodH p).mp hp
    exact (prodV p).mpr ⟨i,hi,x,(code x).mpr (.inl hx),ix⟩
  have Gv : M.MemberSubset G V := fun p hp => by
    obtain_dep ⟨i,hi,x,hx,ix⟩ := (prodG p).mp hp
    exact (prodV p).mpr ⟨i,hi,x,(code x).mpr (.inr hx),ix⟩
  have disT : ∀ p, M.mem p H → ¬ M.mem p G := by
    intro p hh hg
    obtain_dep ⟨i,hi,x,hx,ix⟩ := (prodH p).mp hh
    obtain_dep ⟨j,hj,y,hy,jy⟩ := (prodG p).mp hg
    have e := (kpair_injective_l M ix jy).2
    exact ed x hx (e.symm ▸ hy)
  exact ⟨B,V,prodB,prodV,cardinal_disjoint_pieces Z src dissrc old hC Hv Gv disT⟩

end Formalizations.MeetingMADNegativeInner

