import Formalizations.MeetingMADNegativeInner.SelectiveSupplyNative
import Formalizations.MeetingMADNegativeInner.FiniteRamseyBasics
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Combinatorics.BlockWidth

/-! Actual selective spacing for a fixed disjoint insertion reservoir.
The growth graph and the homogeneous pair relation are literal internal
sets, and every packet size is an actual internal finite ordinal. -/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Combinatorics
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate GapRoom_d / gapRoom_m (C m lo hi) in M using I :=
  ⟪∃ P, Formula.satisfies_equinumerous_iff(m,P) ∧
    ∀ x ∈ P, x ∈ C ∧ lo ∈ x ∧ x ∈ hi⟫

variable {w C : M.Domain}

/-- An unbounded insertion carrier supplies an actual packet of any
prescribed internal finite size above any prescribed start. -/
theorem gap_room_exists (hw : M.IsOmega w) (inf : InfiniteReal_d M w C)
    {m lo : M.Domain} (hm : M.mem m w) (hl : M.mem lo w) :
    ∃ hi, M.mem hi w ∧ GapRoom_d pairs C m lo hi := by
  obtainₛ D,hD := ⟪x ∈ C | lo ∈ x⟫
  have Dw : M.MemberSubset D w := fun x hx => inf.1 x ((hD x).mp hx).1
  have cofinal j (hj : M.mem j w) : ∃ x, M.mem x D ∧ M.mem j x := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hl hj with eq | lj | jl
    · obtain ⟨x,xc,lx⟩ := inf.2 lo hl
      exact ⟨x,(hD x).mpr ⟨xc,lx⟩,eq ▸ lx⟩
    · obtain ⟨x,xc,jx⟩ := inf.2 j hj
      exact ⟨x,(hD x).mpr ⟨xc,(hw.isOrdinal kp).mem (inf.1 x xc) |>.transitive j jx lo lj⟩,jx⟩
    · obtain ⟨x,xc,lx⟩ := inf.2 lo hl
      exact ⟨x,(hD x).mpr ⟨xc,lx⟩,(hw.isOrdinal kp).mem (inf.1 x xc) |>.transitive lo lx j jl⟩
  have no : ¬ M.CardinalLessOrEqual pairs D m := fun le =>
    (Characteristics.infinite_iff Z hw Dw).mpr cofinal ⟨m,hm,le⟩
  obtain ⟨P,PD,size⟩ := bl_ordinal_packet_l pairs zf (hw.isOrdinal kp) (hw.members_areOrdinals kp m hm) Dw no
  -- The packet theorem above is applied to the literal tail D. Its
  -- finite size provides a single actual cutoff above all its points.
  obtain ⟨F,b⟩ := size.symm zf pairs
  have fin : Finite_d pairs w P := ⟨m,hm,F,b.1⟩
  obtain ⟨hi,hhi,Ph⟩ := ZF.finite_nat_bound_l pairs zf hw fin (fun x hx => Dw x (PD x hx))
  exact ⟨hi,hhi,P,size,fun x hx => ⟨((hD x).mp (PD x hx)).1,((hD x).mp (PD x hx)).2,Ph x hx⟩⟩

theorem gap_room_extend {m lo hi hi' : M.Domain} (hw : M.IsOmega w)
    (hiw : M.mem hi' w) (hhi : M.mem hi hi') (room : GapRoom_d pairs C m lo hi) :
    GapRoom_d pairs C m lo hi' := by
  obtain ⟨P,size,range⟩ := room
  exact ⟨P,size,fun x hx => ⟨(range x hx).1,(range x hx).2.1,
    (hw.members_areOrdinals kp hi' hiw).transitive hi hhi x (range x hx).2.2⟩⟩

/-- A larger available packet may be shrunk to a prescribed smaller
internal ordinal size without moving its endpoints. -/
theorem gap_room_shrink {m k lo hi : M.Domain} (hw : M.IsOmega w) (hk : M.mem k w)
    (mk : M.mem m k) (subC : M.MemberSubset C w) (room : GapRoom_d pairs C k lo hi) :
    GapRoom_d pairs C m lo hi := by
  obtain ⟨P,size,range⟩ := room
  have Pw : M.MemberSubset P w := fun x hx => subC x (range x hx).1
  have no : ¬ M.CardinalLessOrEqual pairs P m := by
    intro le
    obtain ⟨F,b⟩ := size
    obtain ⟨G,g⟩ := le
    exact ZF.finite_ordinal_not_le_l pairs zf hw k hk m mk
      (ZF.exists_compositionInjection zf pairs b.1 g)
  obtain ⟨T,TP,size'⟩ := bl_ordinal_packet_l pairs zf (hw.isOrdinal kp)
    (hw.members_areOrdinals kp m ((hw.isOrdinal kp).transitive k hk m mk)) Pw no
  exact ⟨T,size',fun x hx => range x (TP x hx)⟩

variable {U A H Y : M.Domain}

/-- The exact spacing receiver for the permanent-poison construction.
All gaps of the selected U-set eventually have room for EVERY fixed
internal finite packet size, and the initial gap above any fixed start
also has the required room. -/
theorem native_selective_spacing (hw : M.IsOmega w) (sel : NativeSelective pairs w A U)
    (large : M.mem Y U) (outside : ∀ x, M.mem x Y ↔ M.mem x H ∧ ¬ M.mem x C)
    (inf : InfiniteReal_d M w C) :
    ∃ J, M.mem J U ∧ M.MemberSubset J Y ∧
      (∀ x, M.mem x J → M.mem x H ∧ ¬ M.mem x C) ∧
      ∀ m, M.mem m w → ∀ lo, M.mem lo w → ∃ c, M.mem c w ∧
        (∀ x, M.mem x J → M.mem c x → GapRoom_d pairs C m lo x) ∧
        (∀ x y, M.mem x J → M.mem y J → M.mem c x → M.mem x y → GapRoom_d pairs C m x y) := by
  let ρ := (Definable.nilEnv C).push C
  let φ : BinarySchema 1 := {code := closedₛ gapRoom_m (.bound 2) (.bound 1) (.bound 1) .newest}
  have read i y : φ.denote ρ i y ↔ GapRoom_d pairs C i i y :=
    readₛ gapRoom_sat_l pairs Z.1 ((ρ.push i).push y) (.bound 2) (.bound 1) (.bound 1) .newest
  obtain_dep ⟨f,fn,book⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X:=w) (Y:=w) (by
    intro i hi
    obtain ⟨v,vw,h⟩ := gap_room_exists Z hw inf hi hi
    exact ⟨v,vw,(read i v).mpr h⟩)
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct zf pairs w w
  obtainₛ R,law := ⟪p ∈ P | ∃ x y t, kpair_sat_l(p,x,y) ∧ entry_sat_l(x,t,f) ∧ t ∈ y⟫
  have edge x y (xw : M.mem x w) (yw : M.mem y w) : Entry_d M x y R ↔
      ∃ t, Entry_d M x t f ∧ M.mem t y := by
    constructor
    · rintro ⟨p,pa,pr⟩
      obtain ⟨_,i,j,t,pair,it,tj⟩ := (law p).mp pr
      obtain ⟨ei,ej⟩ := kpair_injective_l M pair pa
      subst i
      subst j
      exact ⟨t,it,tj⟩
    · rintro ⟨t,xt,ty⟩
      obtain_dep ⟨p,pair⟩ := pairs.total x y
      exact ⟨p,pair,(law p).mpr ⟨(prod p).mpr ⟨x,xw,y,yw,pair⟩,x,y,t,pair,xt,ty⟩⟩
  obtain ⟨D,dU,mono⟩ := sel.ramsey R
  have Dw := sel.free.ultra.1.1 D dU
  have good : ∀ x y, M.mem x D → M.mem y D → M.mem x y →
      ∀ t, Entry_d M x t f → M.mem t y := by
    rcases mono with yes | no
    · intro x y dx dy xy t xt
      obtain ⟨v,xv,vy⟩ := (edge x y (Dw x dx) (Dw y dy)).mp (yes x dx y dy xy)
      exact fn.1.2 x v t xv xt ▸ vy
    · obtain ⟨x,dx⟩ := sel.free.ultra.2.1 D dU
      obtain_dep ⟨t,tw,xt⟩ := fn.2.2 x (Dw x dx)
      obtain ⟨u,uw,xu,tu⟩ : ∃ u, M.mem u w ∧ M.mem x u ∧ M.mem t u := by
        rcases (hw.isOrdinal kp).compare_eq_l Z.1 (Dw x dx) tw with eq | lt | gt
        · obtain_dep ⟨u,s,uw⟩ := hw.1.2 t tw
          exact ⟨u,uw,eq.symm ▸ s.predecessor_mem,s.predecessor_mem⟩
        · obtain_dep ⟨u,s,uw⟩ := hw.1.2 t tw
          exact ⟨u,uw,(s x).mpr (.inl lt),s.predecessor_mem⟩
        · obtain_dep ⟨u,s,uw⟩ := hw.1.2 x (Dw x dx)
          exact ⟨u,uw,s.predecessor_mem,(s t).mpr (.inl gt)⟩
      obtain ⟨y,dy,uy⟩ := free_member_cofinal Z hw sel.free.ultra sel.free.infinite dU uw
      have oy := hw.members_areOrdinals kp y (Dw y dy)
      exact (no x dx y dy (oy.transitive u uy x xu) ((edge x y (Dw x dx) (Dw y dy)).mpr
        ⟨t,xt,oy.transitive u uy t tu⟩)).elim
  obtain ⟨J,jU,jD,jY⟩ := sel.free.ultra.1.2.2.2 D Y dU large
  have Jw := sel.free.ultra.1.1 J jU
  refine ⟨J,jU,jY,fun x hx => (outside x).mp (jY x hx),fun m hm lo hl => ?_⟩
  obtain ⟨hi,hiw,first⟩ := gap_room_exists Z hw inf hm hl
  obtain ⟨c,cw,mc,hic⟩ : ∃ c, M.mem c w ∧ (m = c ∨ M.mem m c) ∧ (hi = c ∨ M.mem hi c) := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hm hiw with eq | lt | gt
    · exact ⟨hi,hiw,.inl eq,.inl rfl⟩
    · exact ⟨hi,hiw,.inr lt,.inl rfl⟩
    · exact ⟨m,hm,.inl rfl,.inr gt⟩
  have below {x a} (xj : M.mem x J) (cx : M.mem c x) (ac : a = c ∨ M.mem a c) : M.mem a x :=
    ac.elim (fun e => e.symm ▸ cx) (fun h => (hw.members_areOrdinals kp x (Jw x xj)).transitive c cx a h)
  refine ⟨c,cw,fun x xj cx => gap_room_extend Z hw (Jw x xj) (below xj cx hic) first,?_⟩
  intro x y xj yj cx xy
  obtain_dep ⟨t,tw,xt⟩ := fn.2.2 x (Jw x xj)
  have ty := good x y (jD x xj) (jD y yj) xy t xt
  have r := gap_room_extend Z hw (Jw y yj) ty ((read x t).mp (book x t xt))
  exact gap_room_shrink Z hw (Jw x xj) (below xj cx mc) inf.1 r

end Formalizations.MeetingMADNegativeInner
