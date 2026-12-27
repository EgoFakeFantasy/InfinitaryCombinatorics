import Formalizations.MeetingMADNegativeInner.NativeReciprocalRelabel
import Formalizations.MeetingMADNegativeInner.NativeGridImages

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

/-- Put any set supported by two named points into a two-point carrier. -/
theoremₛ two_point_bound {X I a b c d : M.Domain}
    (ci : M.mem c I) (di : M.mem d I) (ne : c ≠ d)
    (cover : ∀ x, M.mem x X → x=a ∨ x=b) : M.CardinalLessOrEqual pairs X I := by
  obtainₛ f,fn,law := ⟪x ∈ X ↦ y ∈ I | (x=a ∧ y=c) ∨ (x≠a ∧ y=d)⟫ using pairs
  case total =>
    intro x _
    exact (Classical.em (x=a)).elim (fun h => ⟨c,.inl ⟨h,rfl⟩⟩) (fun h => ⟨d,.inr ⟨h,rfl⟩⟩)
  case unique =>
    rintro x _ y y' (⟨h,e⟩ | ⟨h,e⟩) (⟨h',e'⟩ | ⟨h',e'⟩)
    · exact e.trans e'.symm
    · exact (h' h).elim
    · exact (h h').elim
    · exact e.trans e'.symm
  case bound =>
    rintro x y _ (⟨_,e⟩ | ⟨_,e⟩)
    · exact e.symm ▸ ci
    · exact e.symm ▸ di
  refine ⟨f,fn,?_⟩
  intro x y v xv yv
  rcases ((law x v).mp xv).2 with ⟨h,e⟩ | ⟨h,e⟩ <;>
    rcases ((law y v).mp yv).2 with ⟨h',e'⟩ | ⟨h',e'⟩
  · exact h.trans h'.symm
  · exact (ne (e.symm.trans e')).elim
  · exact (ne (e'.symm.trans e)).elim
  · exact ((cover x (fn.input_mem_of_pairMember xv)).resolve_left h).trans
      ((cover y (fn.input_mem_of_pairMember yv)).resolve_left h').symm

/-- Pull the actual successor weights on physical indices back through
the literal grid flattening. -/
theoremₛ harmonic_pullback_weight {w W F g : M.Domain}
    (bij : M.IsSetBijectionFromTo pairs F W w)
    (harm : HarmonicWeight_d pairs w g) :
    ∃ h, M.IsSetFunctionFromTo pairs h W w ∧
      ∀ p x d, Entry_d M p x F → (Entry_d M p d h ↔ Entry_d M x d g) := by
  obtainₛ h,fn,law := ⟪p ∈ W ↦ d ∈ w | ∃ x, entry_sat_l(p,x,F) ∧ entry_sat_l(x,d,g)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨x,xw,px⟩ := bij.1.1.2.2 p hp
    obtain_dep ⟨d,dw,xd⟩ := harm.1.2.2 x xw
    exact ⟨d,x,px,xd⟩
  case unique =>
    rintro p _ d d' ⟨x,px,xd⟩ ⟨x',px',xd'⟩
    have e := bij.1.1.1.2 p x x' px px'
    subst x'
    exact harm.1.1.2 x d d' xd xd'
  case bound =>
    rintro p d _ ⟨x,px,xd⟩
    exact harm.1.output_mem_of_pairMember xd
  refine ⟨h,fn,fun p x d px => ⟨?_,?_⟩⟩
  · intro hd
    obtain_dep ⟨x',px',xd⟩ := ((law p d).mp hd).2
    exact (bij.1.1.1.2 p x' x px' px) ▸ xd
  · intro xd
    exact (law p d).mpr ⟨bij.1.1.input_mem_of_pairMember px,x,px,xd⟩

/-- The actual harmonic denominator x+1 of a flattened grid point is
between one quarter of its dyadic denominator and the whole dyadic
denominator. The fixed multiplier is the power set of a two-element
ordinal, not an external number or an asymptotic estimate. -/
theoremₛ harmonic_dyadic_denominator_compare {w K W F f g h : M.Domain}
    (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (bij : M.IsSetBijectionFromTo pairs F W w) (order : GridOrderLaw F)
    (book : DyadicDenominatorBook_d pairs w K W f)
    (harm : HarmonicWeight_d pairs w g)
    (pulled : ∀ p x d, Entry_d M p x F → (Entry_d M p d h ↔ Entry_d M x d g)) :
    ∃ L, Finite_d pairs w L ∧
      ∀ p b d, Entry_d M p b h → Entry_d M p d f →
        M.CardinalLessOrEqual pairs b d ∧
        ∃ R, M.IsCartesianProduct pairs R L b ∧ M.CardinalLessOrEqual pairs d R := by
  obtain_dep ⟨o,empty,ow⟩ := hw.1.1
  obtain_dep ⟨one,oneSu,onew⟩ := hw.1.2 o ow
  obtain_dep ⟨two,twoSu,twow⟩ := hw.1.2 one onew
  have oto : M.mem o two := (twoSu o).mpr (.inl oneSu.predecessor_mem)
  have o'one : o ≠ one := fun e => empty o (e.symm ▸ oneSu.predecessor_mem)
  obtain_dep ⟨L,lPow⟩ := ZF.exists_powerSet zf two
  have lfin := ZF.finite_power_l zf pairs hw (show Finite_d pairs w two from
    ⟨two,twow,CantorMass.refl Z two⟩) lPow
  refine ⟨L,lfin,?_⟩
  intro p b d pb pd
  have pW := book.1.input_mem_of_pairMember pd
  obtain_dep ⟨i,iw,k,a,ik,ak,pa⟩ := (grid.2.2 p).mp pW
  obtain_dep ⟨x,xw,px⟩ := bij.1.1.2.2 p pW
  have xb := (pulled p x b px).mp pb
  have bs := harm.2 x b xb
  have bw := harm.1.output_mem_of_pairMember xb
  obtain_dep ⟨s,su,sw⟩ := hw.1.2 i iw
  obtain_dep ⟨Ps,ps⟩ := ZF.exists_powerSet zf s
  have eq := dyadic_denominator_size Z grid book pa su pd ps
  obtain_dep ⟨e,eb⟩ := eq
  obtain_dep ⟨e',e'b⟩ := (show M.Equinumerous pairs d Ps from ⟨e,eb⟩).symm zf pairs
  have bd := CantorMass.trans Z (grid_flat_through_row_upper Z hw grid bij order pa px bs su ps) ⟨e',e'b.1⟩
  have stage : ∃ t, M.mem t w ∧ M.MemberSubset t s ∧
      (∀ j, M.mem j s → ¬ M.mem j t → j=t ∨ j=i) ∧
      ∀ Pt, M.IsPowerSetOf Pt t → M.CardinalLessOrEqual pairs Pt b := by
    by_cases ne : ∃ j, M.mem j i
    · obtain_dep ⟨t,_,ti⟩ := hw.exists_predecessor_of_mem_of_nonempty zf iw ne
      have tw := (hw.isOrdinal kp).transitive i iw t ti.predecessor_mem
      have ts : M.MemberSubset t s := fun j hj => (su j).mpr (.inl ((ti j).mpr (.inl hj)))
      refine ⟨t,tw,ts,?_,?_⟩
      · intro j js jt
        rcases (su j).mp js with ji | eq
        · rcases (ti j).mp ji with jt' | e
          · exact (jt jt').elim
          · exact .inl (Z.1.eq_of_same_members j t e)
        · exact .inr (Z.1.eq_of_same_members j i eq)
      · intro Pt pt
        exact CantorMass.trans Z (grid_flat_previous_row_bound Z hw grid bij order pa px ti.predecessor_mem pt)
          (CantorMass.inc Z (fun j hj => (bs j).mpr (.inl hj)))
    · have ei := Z.1.eq_of_same_members i o (fun j => ⟨fun h => (ne ⟨j,h⟩).elim,fun h => (empty j h).elim⟩)
      refine ⟨i,iw,fun j hj => (su j).mpr (.inl hj),?_,?_⟩
      · intro j js jt
        exact ((su j).mp js).elim (fun h => (jt h).elim) (fun e => .inr (Z.1.eq_of_same_members j i e))
      · intro Pt pt
        obtainₛ g',gn,law := ⟪B ∈ Pt ↦ y ∈ b | y=x⟫
        case bound => intro B y h e; exact e.symm ▸ bs.predecessor_mem
        refine ⟨g',gn,?_⟩
        intro A B y ay by'
        exact Z.1.eq_of_same_members A B (fun j => ⟨
          fun hj => (ne ⟨j,(pt A).mp (gn.input_mem_of_pairMember ay) j hj⟩).elim,
          fun hj => (ne ⟨j,(pt B).mp (gn.input_mem_of_pairMember by') j hj⟩).elim⟩)
  obtain_dep ⟨t,tw,ts,cover,ptb⟩ := stage
  obtainₛ T,tLaw := ⟪j ∈ s | j ∉ t⟫
  obtain_dep ⟨Pt,pt⟩ := ZF.exists_powerSet zf t
  obtain_dep ⟨Ptail,pTail⟩ := ZF.exists_powerSet zf T
  obtain_dep ⟨R,rprod⟩ := ZF.exists_cartesianProduct zf pairs L b
  obtain_dep ⟨U,uProd⟩ := ZF.exists_cartesianProduct zf pairs Pt Ptail
  obtain_dep ⟨V,vProd⟩ := ZF.exists_cartesianProduct zf pairs b L
  obtain_dep ⟨u,ub⟩ := two_point_bound Z oto twoSu.predecessor_mem o'one
    (fun j hj => cover j ((tLaw j).mp hj).1 ((tLaw j).mp hj).2)
  have tailL := ZF.power_injection_l pairs zf pTail lPow ub
  have dR := CantorMass.trans Z ⟨e,eb.1⟩ (CantorMass.trans Z
    (power_split_injection Z ts tLaw pt ps pTail uProd)
    (CantorMass.trans Z (CantorMass.product Z uProd vProd (ptb Pt pt) tailL)
      (CantorMass.swap Z vProd rprod)))
  exact ⟨bd,R,rprod,dR⟩

/-- One physical order-preserving flattening gives exact equality of
the dyadic and harmonic smallness notions for all actual subsets. -/
theoremₛ dyadic_harmonic_flatten_equivalence {w K W F : M.Domain}
    (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (bij : M.IsSetBijectionFromTo pairs F W w) (order : GridOrderLaw F) :
    ∀ X Y, M.MemberSubset X W → GridImage_d M F X Y →
      (DyadicSmall_d pairs w K W X ↔ HarmonicSmall_d pairs w Y) := by
  obtain_dep ⟨f,book⟩ := dyadic_denominator_book_exists Z hw grid
  obtain_dep ⟨g,harm⟩ := harmonic_weight_exists Z hw
  obtain_dep ⟨h,hfn,pulled⟩ := harmonic_pullback_weight Z bij harm
  obtain_dep ⟨L,finL,compare⟩ := harmonic_dyadic_denominator_compare Z hw grid bij order book harm pulled
  intro X Y XW im
  have Yw : M.MemberSubset Y w := fun y hy => by
    obtain ⟨p,_,py⟩ := (im y).mp hy
    exact bij.1.1.output_mem_of_pairMember py
  have hf p (hp : M.mem p X) : ∃ d, Entry_d M p d h :=
    (hfn.2.2 p (XW p hp)).imp (fun _ h => h.2)
  have ff p (hp : M.mem p X) : ∃ d, Entry_d M p d f :=
    (book.1.2.2 p (XW p hp)).imp (fun _ h => h.2)
  have same : ReciprocalSmall_d pairs w X f ↔ ReciprocalSmall_d pairs w X h :=
    ⟨fun small => reciprocal_small_scaled Z hw finL small
      (fun p b d _ pb pd => (compare p b d pb pd).2) ff,
      fun small => reciprocal_small_mono Z small
        (fun p b d _ pb pd => (compare p b d pb pd).1) hf⟩
  constructor
  · intro dy
    have small := same.mp ((dyadic_small_iff_reciprocal Z hw grid XW book).mp dy)
    exact ⟨Yw,g,harm,reciprocal_small_relabel Z hw bij XW Yw im pulled small⟩
  · rintro ⟨_,g',harm',small⟩
    have hg : ∀ x d, Entry_d M x d g' ↔ Entry_d M x d g := by
      intro x d
      constructor
      · intro xd
        obtain_dep ⟨b,_,xb⟩ := harm.1.2.2 x (harm'.1.input_mem_of_pairMember xd)
        exact ((harm.2 x b xb).eq Z.1 (harm'.2 x d xd)) ▸ xb
      · intro xd
        obtain_dep ⟨b,_,xb⟩ := harm'.1.2.2 x (harm.1.input_mem_of_pairMember xd)
        exact ((harm'.2 x b xb).eq Z.1 (harm.2 x d xd)) ▸ xb
    obtain_dep ⟨F',inv,read⟩ := ZF.exists_inverseBijectionWithPairs zf pairs bij
    have im' : ∀ p, M.mem p X ↔ ∃ y, M.mem y Y ∧ Entry_d M y p F' := by
      intro p
      constructor
      · intro px
        obtain_dep ⟨x,xw,px'⟩ := bij.1.1.2.2 p (XW p px)
        exact ⟨x,(im x).mpr ⟨p,px,px'⟩,(read x p).mpr px'⟩
      · rintro ⟨x,xY,xp⟩
        obtain_dep ⟨p',p'X,p'x⟩ := (im x).mp xY
        have eq := bij.1.2 p' p x p'x ((read x p).mp xp)
        exact eq ▸ p'X
    have small' := reciprocal_small_relabel Z hw inv Yw XW im'
      (fun y p d yp => (hg y d).trans ((pulled p y d ((read y p).mp yp)).symm)) small
    exact (dyadic_small_iff_reciprocal Z hw grid XW book).mpr (same.mpr small')

#print axioms harmonic_dyadic_denominator_compare
#print axioms dyadic_harmonic_flatten_equivalence
end Formalizations.MeetingMADNegativeInner
