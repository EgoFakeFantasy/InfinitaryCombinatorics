import Formalizations.MeetingMADNegativeInner.RichInsert

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

/-- A disjoint subset of a k-packet, after deleting a raw subpacket
equicardinal to the internal tail k minus r, has cardinal at most r.
The proof constructs an actual injection k+1 into k if this fails. -/
theoremₛ raw_complement_bound {w k r T p Q B : M.Domain}
    (hw : M.IsOmega w) (hk : M.mem k w) (hr : M.mem r k)
    (hT : ∀ x, M.mem x T ↔ M.mem x k ∧ ¬ M.mem x r)
    (hp : M.Equinumerous pairs T p) (hQ : M.Equinumerous pairs k Q)
    (hpQ : M.MemberSubset p Q) (hBQ : M.MemberSubset B Q)
    (dis : ∀ x, M.mem x p → ¬ M.mem x B) :
    M.CardinalLessOrEqual pairs B r := by
  classical
  apply Classical.byContradiction
  intro big
  let o := hw.isOrdinal kp
  have ko := o.mem hk
  have ro := ko.mem hr
  have hrw := o.transitive k hk r hr
  obtain_dep ⟨s,hs,hsw⟩ := hw.1.2 r hrw
  obtain_dep ⟨l,hl,hlw⟩ := hw.1.2 k hk
  obtain_dep ⟨F,f⟩ := hp
  obtain_dep ⟨G,g⟩ := hQ.symm zf pairs
  obtain_dep ⟨J,j⟩ := ZF.exists_inclusionInjection zf pairs hBQ
  have bbound := ZF.exists_compositionInjection zf pairs j g.1
  obtain_dep ⟨d,H,hd,h⟩ := ZF.bounded_cardinal_l pairs zf ko bbound
  have rd : M.mem r d := by
    rcases KP.ordinal_trichotomy_l kp ro hd.1 with eq | lt | gt
    · subst d
      obtain_dep ⟨I,ii⟩ := (show M.Equinumerous pairs r B from ⟨H,h⟩).symm zf pairs
      exact (big ⟨I,ii.1⟩).elim
    · exact lt
    · obtain_dep ⟨I,ii⟩ := (show M.Equinumerous pairs d B from ⟨H,h⟩).symm zf pairs
      obtain_dep ⟨K,kk⟩ := ZF.exists_inclusionInjection zf pairs (ro.transitive d gt)
      exact (big (ZF.exists_compositionInjection zf pairs ii.1 kk)).elim
  have ssub : M.MemberSubset s d := fun x hx =>
    ((hs x).mp hx).elim (hd.1.transitive r rd x) (fun eq => Z.1.eq_of_same_members x r eq ▸ rd)
  obtain_dep ⟨I,ii⟩ := ZF.exists_inclusionInjection zf pairs ssub
  obtain_dep ⟨J,jj⟩ := ZF.exists_compositionInjection zf pairs ii h.1
  have hD x (hx : M.mem x l) : (M.mem x T ∨ M.mem x r) ∨ x = k := by
    rcases (hl x).mp hx with hxk | eq
    · by_cases xr : M.mem x r
      · exact Or.inl (.inr xr)
      · exact Or.inl (.inl ((hT x).mpr ⟨hxk,xr⟩))
    · exact Or.inr (Z.1.eq_of_same_members x k eq)
  have rT x (hx : M.mem x T) : ¬ M.mem x r := ((hT x).mp hx).2
  have Tk x (hx : M.mem x T) : x ≠ k := fun eq =>
    KP.mem_irrefl_d kp k (eq ▸ ((hT x).mp hx).1)
  have rk x (hx : M.mem x r) : x ≠ k := fun eq =>
    KP.mem_irrefl_d kp k (eq ▸ ko.transitive r hr x hx)
  have rs x (hx : M.mem x r) : M.mem x s := (hs x).mpr (.inl hx)
  obtainₛ L,lf,edge := ⟪x ∈ l ↦ y ∈ Q |
    (x ∈ T ∧ ⟨x,y⟩[_] ∈ F) ∨
    (x ∈ r ∧ ⟨x,y⟩[_] ∈ J) ∨
    (x = k ∧ ⟨r,y⟩[_] ∈ J)⟫ using pairs
  case total =>
    intro x hx
    rcases hD x hx with (xt | xr) | eq
    · obtain_dep ⟨y,_,xy⟩ := f.1.1.2.2 x xt
      exact ⟨y,.inl ⟨xt,xy⟩⟩
    · obtain_dep ⟨y,_,xy⟩ := jj.1.2.2 x (rs x xr)
      exact ⟨y,.inr (.inl ⟨xr,xy⟩)⟩
    · obtain_dep ⟨y,_,xy⟩ := jj.1.2.2 r hs.predecessor_mem
      exact ⟨y,.inr (.inr ⟨eq,xy⟩)⟩
  case unique =>
    intro x _ y z hy hz
    rcases hy with ⟨xt,ht⟩ | ⟨xr,hr'⟩ | ⟨xe,he⟩ <;>
      rcases hz with ⟨xt',ht'⟩ | ⟨xr',hr''⟩ | ⟨xe',he'⟩
    · exact f.1.1.1.2 x y z ht ht'
    · exact (rT x xt xr').elim
    · exact (Tk x xt xe').elim
    · exact (rT x xt' xr).elim
    · exact jj.1.1.2 x y z hr' hr''
    · exact (rk x xr xe').elim
    · exact (Tk x xt' xe).elim
    · exact (rk x xr' xe).elim
    · exact jj.1.1.2 r y z he he'
  case bound =>
    intro x y hx hy
    rcases hy with ⟨_,hxy⟩ | ⟨_,hxy⟩ | ⟨_,hxy⟩
    · exact hpQ y (f.1.1.output_mem_of_pairMember hxy)
    · exact hBQ y (jj.1.output_mem_of_pairMember hxy)
    · exact hBQ y (jj.1.output_mem_of_pairMember hxy)
  have linj : M.IsSetInjectionFromTo pairs L l Q := by
    refine ⟨lf,?_⟩
    intro x y z xz yz
    have hx := ((edge x z).mp xz).2
    have hy := ((edge y z).mp yz).2
    rcases hx with ⟨xt,ht⟩ | ⟨xr,hxr⟩ | ⟨xe,hxe⟩ <;>
      rcases hy with ⟨yt,ht'⟩ | ⟨yr,hyr⟩ | ⟨ye,hye⟩
    · exact f.1.2 x y z ht ht'
    · exact (dis z (f.1.1.output_mem_of_pairMember ht) (jj.1.output_mem_of_pairMember hyr)).elim
    · exact (dis z (f.1.1.output_mem_of_pairMember ht) (jj.1.output_mem_of_pairMember hye)).elim
    · exact (dis z (f.1.1.output_mem_of_pairMember ht') (jj.1.output_mem_of_pairMember hxr)).elim
    · exact jj.2 x y z hxr hyr
    · have e := jj.2 x r z hxr hye
      exact (KP.mem_irrefl_d kp r (e ▸ xr)).elim
    · exact (dis z (f.1.1.output_mem_of_pairMember ht') (jj.1.output_mem_of_pairMember hxe)).elim
    · have e := jj.2 r y z hxe hyr
      exact (KP.mem_irrefl_d kp r (e.symm ▸ yr)).elim
    · exact xe.trans ye.symm
  exact (ZF.finite_ordinal_not_le_l pairs zf hw l hlw k hl.predecessor_mem
    (ZF.exists_compositionInjection zf pairs linj g.1)).elim

/-- Every internally large menu inside a selected packet contains a
genuine raw point, not merely an old anchor. -/
theorem rich_menu_raw_point {w k r T p Q B : M.Domain}
    (hw : M.IsOmega w) (hk : M.mem k w) (hr : M.mem r k)
    (hT : ∀ x, M.mem x T ↔ M.mem x k ∧ ¬ M.mem x r)
    (hp : M.Equinumerous pairs T p) (hQ : M.Equinumerous pairs k Q)
    (hpQ : M.MemberSubset p Q) (hBQ : M.MemberSubset B Q)
    (large : ¬ M.CardinalLessOrEqual pairs B r) :
    ∃ x, M.mem x p ∧ M.mem x B := by
  apply Classical.byContradiction
  intro dis
  exact large (raw_complement_bound Z hw hk hr hT hp hQ hpQ hBQ (fun x hx hy => dis ⟨x,hx,hy⟩))

variable (M : Structure.{u}) in
set_predicate MenuHit_d / menuHit_m (B x) in M := ⟪x ∈ B⟫

/-- Select one raw point from each of an actual family of large menus.
The resulting anchor set is an actual internal range, and one chosen
preimage per anchor proves its cardinal is at most the number of menus.
No external enumeration of the menus or distinctness assumption is used. -/
theoremₛ select_menu_anchors {w k r T p Q Menus : M.Domain}
    (hw : M.IsOmega w) (hk : M.mem k w) (hr : M.mem r k)
    (hT : ∀ x, M.mem x T ↔ M.mem x k ∧ ¬ M.mem x r)
    (hp : M.Equinumerous pairs T p) (hQ : M.Equinumerous pairs k Q)
    (hpQ : M.MemberSubset p Q)
    (large : ∀ B, M.mem B Menus → M.MemberSubset B Q ∧ ¬ M.CardinalLessOrEqual pairs B r) :
    ∃ C, M.MemberSubset C p ∧ M.CardinalLessOrEqual pairs C Menus ∧
      ∀ B, M.mem B Menus → ∃ x, M.mem x C ∧ M.mem x B := by
  let ρ := Definable.nilEnv p
  let φ : BinarySchema 0 := { code := closedₛ menuHit_m (.bound 1) .newest }
  have read B x : φ.denote ρ B x ↔ MenuHit_d M B x :=
    readₛ menuHit_sat_l M ((ρ.push B).push x) (.bound 1) .newest
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ
    (X := Menus) (Y := p) (by
      intro B hB
      obtain_dep ⟨x,hxp,hxB⟩ := rich_menu_raw_point Z hw hk hr hT hp hQ hpQ (large B hB).1 (large B hB).2
      exact ⟨x,hxp,(read B x).mpr hxB⟩)
  obtain_dep ⟨C,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have Cp : M.MemberSubset C p := fun x hx =>
    ((ran x).mp hx).elim (fun B h => fn.output_mem_of_pairMember h)
  let η := (Definable.nilEnv f).push f
  let ψ : BinarySchema 1 := {
    code := closedₛ entry_m .newest (.bound 1) (.bound 2) }
  have read' x B : ψ.denote η x B ↔ Entry_d M B x f :=
    readₛ entry_sat_l M Z.1 ((η.push x).push B) .newest (.bound 1) (.bound 2)
  obtain_dep ⟨g,gn,chooseB⟩ := ZFC.uniformize_formula_l pairs Z ψ η
    (X := C) (Y := Menus) (by
      intro x hx
      obtain_dep ⟨B,Bx⟩ := (ran x).mp hx
      exact ⟨B,fn.input_mem_of_pairMember Bx,(read' x B).mpr Bx⟩)
  have ginj : M.IsSetInjective pairs g := fun x y B xB yB =>
    fn.1.2 B x y ((read' x B).mp (chooseB x B xB)) ((read' y B).mp (chooseB y B yB))
  refine ⟨C,Cp,⟨g,gn,ginj⟩,?_⟩
  intro B hB
  obtain_dep ⟨x,_,Bx⟩ := fn.2.2 B hB
  exact ⟨x,(ran x).mpr ⟨B,Bx⟩,(read B x).mp (pick B x Bx)⟩

end Formalizations.MeetingMADNegativeInner

