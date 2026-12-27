import Formalizations.MeetingMADNegativeInner.RichAnchorRank

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

/- Local spelling of A's identical actual row split certificate. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate LocalSplit_d / localSplit_m (B r h) in M using I :=
  ⟪∃ U V, (∀ x, x ∈ B ↔ x ∈ U ∨ x ∈ V) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(U,r) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(V,h)⟫

/-- The image of an actual subset under a bijection is equicardinal
to that subset, with its literal membership relation. -/
theoremₛ image_subset_bijection {k Q e B : M.Domain}
    (bij : M.IsSetBijectionFromTo pairs e k Q) (sub : M.MemberSubset B k) :
    ∃ D, (∀ x, M.mem x D ↔ M.mem x Q ∧ ∃ i, M.mem i B ∧ Entry_d M i x e) ∧
      M.Equinumerous pairs B D := by
  obtainₛ D,law := ⟪x ∈ Q | ∃ i ∈ B, entry_sat_l(i,x,e)⟫
  obtainₛ f,fn,edge := ⟪i ∈ B ↦ x ∈ D | entry_sat_l(i,x,e)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨x,_,ix⟩ := bij.1.1.2.2 i (sub i hi)
    exact ⟨x,ix⟩
  case unique => exact fun i _ x y ix iy => bij.1.1.1.2 i x y ix iy
  case bound =>
    intro i x hi ix
    exact (law x).mpr ⟨bij.1.1.output_mem_of_pairMember ix,i,hi,ix⟩
  refine ⟨D,law,f,⟨fn,?_⟩,?_⟩
  · intro i j x ix jx
    exact bij.1.2 i j x ((edge i x).mp ix).2 ((edge j x).mp jx).2
  · intro x hx
    obtain_dep ⟨_,i,hi,ix⟩ := (law x).mp hx
    exact ⟨i,hi,(edge i x).mpr ⟨hi,ix⟩⟩

theoremₛ localSplit_transport {P Q r h : M.Domain}
    (eq : M.Equinumerous pairs P Q) (small : LocalSplit_d pairs P r h) :
    LocalSplit_d pairs Q r h := by
  obtain_dep ⟨e,bj⟩ := eq
  obtain_dep ⟨U,V,un,ur,vh⟩ := small
  obtain_dep ⟨U',ulaw,ueq⟩ := image_subset_bijection Z bj (fun x hx => (un x).mpr (.inl hx))
  obtain_dep ⟨V',vlaw,veq⟩ := image_subset_bijection Z bj (fun x hx => (un x).mpr (.inr hx))
  obtain_dep ⟨f,hf⟩ := ueq.symm zf pairs
  obtain_dep ⟨g,hg⟩ := veq.symm zf pairs
  refine ⟨U',V',?_,CantorMass.trans Z ⟨f,hf.1⟩ ur,
    CantorMass.trans Z ⟨g,hg.1⟩ vh⟩
  intro x
  constructor
  · intro hx
    obtain_dep ⟨i,hi,ix⟩ := bj.2 x hx
    exact ((un i).mp hi).elim (fun h => .inl ((ulaw x).mpr ⟨hx,i,h,ix⟩))
      (fun h => .inr ((vlaw x).mpr ⟨hx,i,h,ix⟩))
  · intro h
    exact h.elim (fun hx => ((ulaw x).mp hx).1) (fun hx => ((vlaw x).mp hx).1)

theorem localSplit_left {B r h : M.Domain} (small : M.CardinalLessOrEqual pairs B r) :
    LocalSplit_d pairs B r h := by
  obtainₛ E,empty := ⟪∅[M]⟫
  exact ⟨B,E,fun x => ⟨Or.inl,fun h => h.elim id (fun h => (empty x h).elim)⟩,
    small,ZF.exists_inclusionInjection zf pairs (fun x hx => (empty x hx).elim)⟩

theoremₛ indexed_high_raw_point {w k r h T p Q e B : M.Domain}
    (hw : M.IsOmega w) (hk : M.mem k w) (hr : M.mem r k)
    (hT : ∀ x, M.mem x T ↔ M.mem x k ∧ ¬ M.mem x r)
    (hp : M.Equinumerous pairs T p) (hQ : M.Equinumerous pairs k Q)
    (hpQ : M.MemberSubset p Q) (bj : M.IsSetBijectionFromTo pairs e k Q)
    (sub : M.MemberSubset B k) (high : ¬LocalSplit_d pairs B r h) :
    ∃ x, M.mem x p ∧ ∃ j, M.mem j B ∧ Entry_d M j x e := by
  obtain_dep ⟨D,law,eq⟩ := image_subset_bijection Z bj sub
  have big : ¬ M.CardinalLessOrEqual pairs D r := by
    intro hd
    exact high (localSplit_transport Z (eq.symm zf pairs) (localSplit_left Z hd))
  obtain_dep ⟨x,hxp,hxD⟩ := rich_menu_raw_point Z hw hk hr hT hp hQ hpQ
    (fun x hx => ((law x).mp hx).1) big
  exact ⟨x,hxp,((law x).mp hxD).2⟩

/-- If the raw carrier fits within h, every indexed menu already splits
into an r-small padding piece and an h-small raw piece. -/
theoremₛ indexed_split_if_raw_small {w k r h T p Q e B : M.Domain}
    (hw : M.IsOmega w) (hk : M.mem k w) (hr : M.mem r k)
    (hT : ∀ x, M.mem x T ↔ M.mem x k ∧ ¬ M.mem x r)
    (hp : M.Equinumerous pairs T p) (hQ : M.Equinumerous pairs k Q)
    (hpQ : M.MemberSubset p Q) (bj : M.IsSetBijectionFromTo pairs e k Q)
    (sub : M.MemberSubset B k) (psmall : M.CardinalLessOrEqual pairs p h) :
    LocalSplit_d pairs B r h := by
  obtain_dep ⟨D,law,eq⟩ := image_subset_bijection Z bj sub
  obtainₛ U,ulaw := ⟪x ∈ D | x ∉ p⟫
  obtainₛ V,vlaw := ⟪x ∈ D | x ∈ p⟫
  have ur := raw_complement_bound Z hw hk hr hT hp hQ hpQ
    (fun x hx => ((law x).mp ((ulaw x).mp hx).1).1)
    (fun x hx h => ((ulaw x).mp h).2 hx)
  have vh := CantorMass.trans Z (CantorMass.inc Z (fun x hx => ((vlaw x).mp hx).2)) psmall
  have un x : M.mem x D ↔ M.mem x U ∨ M.mem x V := by
    constructor
    · intro hx
      exact (Classical.em (M.mem x p)).elim (fun h => .inr ((vlaw x).mpr ⟨hx,h⟩))
        (fun h => .inl ((ulaw x).mpr ⟨hx,h⟩))
    · intro hx
      exact hx.elim (fun h => ((ulaw x).mp h).1) (fun h => ((vlaw x).mp h).1)
  exact localSplit_transport Z (eq.symm zf pairs) ⟨U,V,un,ur,vh⟩

variable (M : Structure.{u}) in
set_predicate IndexedMenuHit_d / indexedMenuHit_m (e B x) in M :=
  ⟪∃ j ∈ B, entry_sat_l(j,x,e)⟫

/-- A proper raw anchor set hitting every high indexed menu. The source
menu cardinal bound h is respected even when the model's h is nonstandard. -/
theoremₛ select_indexed_anchors {w k r h T p Q e Menus : M.Domain}
    (hw : M.IsOmega w) (hk : M.mem k w) (hr : M.mem r k)
    (hT : ∀ x, M.mem x T ↔ M.mem x k ∧ ¬ M.mem x r)
    (hp : M.Equinumerous pairs T p) (hQ : M.Equinumerous pairs k Q)
    (hpQ : M.MemberSubset p Q) (bj : M.IsSetBijectionFromTo pairs e k Q)
    (width : M.CardinalLessOrEqual pairs Menus h)
    (sub : ∀ B, M.mem B Menus → M.MemberSubset B k) :
    ∃ C, M.MemberSubset C p ∧ M.CardinalLessOrEqual pairs C h ∧
      ¬ M.CardinalLessOrEqual pairs p C ∧
      ∀ B, M.mem B Menus → ¬ LocalSplit_d pairs B r h →
        ∃ x, M.mem x C ∧ IndexedMenuHit_d M e B x := by
  obtainₛ High,hLaw := ⟪B ∈ Menus | ¬localSplit_sat_l(B,r,h)⟫
  let ρ := (Definable.nilEnv e).push e
  let φ : BinarySchema 1 := {
    code := closedₛ indexedMenuHit_m (.bound 2) (.bound 1) .newest }
  have read B x : φ.denote ρ B x ↔ IndexedMenuHit_d M e B x :=
    readₛ indexedMenuHit_sat_l M Z.1 ((ρ.push B).push x) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := High) (Y := p) (by
    intro B hB
    obtain ⟨bm,big⟩ := (hLaw B).mp hB
    obtain_dep ⟨x,xp,hit⟩ := indexed_high_raw_point Z hw hk hr hT hp hQ hpQ bj (sub B bm) big
    exact ⟨x,xp,(read B x).mpr hit⟩)
  obtain_dep ⟨C,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have Cp : M.MemberSubset C p := fun x hx =>
    ((ran x).mp hx).elim (fun B h => fn.output_mem_of_pairMember h)
  let η := (Definable.nilEnv f).push f
  let ψ : BinarySchema 1 := {code := closedₛ entry_m .newest (.bound 1) (.bound 2)}
  have read' x B : ψ.denote η x B ↔ Entry_d M B x f :=
    readₛ entry_sat_l M Z.1 ((η.push x).push B) .newest (.bound 1) (.bound 2)
  obtain_dep ⟨g,gn,chooseB⟩ := ZFC.uniformize_formula_l pairs Z ψ η (X := C) (Y := High) (by
    intro x hx
    obtain_dep ⟨B,Bx⟩ := (ran x).mp hx
    exact ⟨B,fn.input_mem_of_pairMember Bx,(read' x B).mpr Bx⟩)
  have ginj : M.IsSetInjective pairs g := fun x y B xB yB =>
    fn.1.2 B x y ((read' x B).mp (chooseB x B xB)) ((read' y B).mp (chooseB y B yB))
  have Ch : M.CardinalLessOrEqual pairs C h := CantorMass.trans Z ⟨g,gn,ginj⟩
    (CantorMass.trans Z (CantorMass.inc Z (fun B hB => ((hLaw B).mp hB).1)) width)
  refine ⟨C,Cp,Ch,?_,?_⟩
  · intro pc
    by_cases nonempty : ∃ B, M.mem B High
    · obtain_dep ⟨B,hB⟩ := nonempty
      have hB' := (hLaw B).mp hB
      exact hB'.2 (indexed_split_if_raw_small Z hw hk hr hT hp hQ hpQ bj (sub B hB'.1)
        (CantorMass.trans Z pc Ch))
    · have rT : M.mem r T := (hT r).mpr ⟨hr,KP.mem_irrefl_d kp r⟩
      obtain_dep ⟨g0,gp⟩ := hp
      obtain_dep ⟨x,xp,_⟩ := gp.1.1.2.2 r rT
      obtain_dep ⟨g1,gpc⟩ := pc
      obtain_dep ⟨y,yC,_⟩ := gpc.1.2.2 x xp
      obtain_dep ⟨B,By⟩ := (ran y).mp yC
      exact nonempty ⟨B,fn.input_mem_of_pairMember By⟩
  · intro B bm high
    have hB := (hLaw B).mpr ⟨bm,high⟩
    obtain_dep ⟨x,_,Bx⟩ := fn.2.2 B hB
    exact ⟨x,(ran x).mpr ⟨B,Bx⟩,(read B x).mp (pick B x Bx)⟩

end Formalizations.MeetingMADNegativeInner

