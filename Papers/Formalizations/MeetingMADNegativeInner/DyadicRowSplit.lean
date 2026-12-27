import Formalizations.MeetingMADNegativeInner.DyadicFiniteBudget
import YesMetaZFC.SetTheory.Card.FiniteFiber

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicRowSplit_d / dyadicRowSplit_m (K X f g i Q) in M using I :=
  ⟪∃ k r s R R₀ R₁, entry_sat_l(i,k,K) ∧ entry_sat_l(i,r,f) ∧ entry_sat_l(i,s,g) ∧
    dyadicSection_sat_l(X,k,i,R) ∧ (∀ a, a ∈ R ↔ a ∈ R₀ ∨ a ∈ R₁) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(R₀,r) ∧ Formula.satisfies_cardinalLessOrEqual_iff(R₁,s) ∧
    kpair_sat_l(Q,R₀,R₁)⟫

variable (M : Structure.{u}) in
set_predicate SplitLeftPoint_d / splitLeftPoint_m (J p) in M :=
  ⟪∃ i a Q R₀ R₁, kpair_sat_l(p,i,a) ∧ entry_sat_l(i,Q,J) ∧ kpair_sat_l(Q,R₀,R₁) ∧ a ∈ R₀⟫

variable (M : Structure.{u}) in
set_predicate SplitRightPoint_d / splitRightPoint_m (J p) in M :=
  ⟪∃ i a Q R₀ R₁, kpair_sat_l(p,i,a) ∧ entry_sat_l(i,Q,J) ∧ kpair_sat_l(Q,R₀,R₁) ∧ a ∈ R₁⟫

variable {w K W X f g : M.Domain}

/-- If every literal row is covered by two budget-bounded pieces, the
whole set has a dyadic budget. The choices of the split pieces are
uniformized as an INTERNAL row history. -/
theorem dyadic_small_of_row_split (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (sub : M.MemberSubset X W) (bf : DyadicBudget_d pairs w f) (bg : DyadicBudget_d pairs w g)
    (split : ∀ i k r s, Entry_d M i k K → Entry_d M i r f → Entry_d M i s g →
      ∃ R R₀ R₁, DyadicSection_d M X k i R ∧ M.IsUnionOfTwo R R₀ R₁ ∧
        M.CardinalLessOrEqual pairs R₀ r ∧ M.CardinalLessOrEqual pairs R₁ s) :
    DyadicSmall_d pairs w K W X := by
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf w
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct zf pairs P P
  let ρ := ((((Definable.nilEnv K).push K).push X).push f).push g
  let φ : BinarySchema 4 := {code := closedₛ dyadicRowSplit_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read i Q : φ.denote ρ i Q ↔ DyadicRowSplit_d pairs K X f g i Q :=
    readₛ dyadicRowSplit_sat_l pairs Z.1 ((ρ.push i).push Q) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X:=w) (Y:=D) (by
    intro i hi
    obtain_dep ⟨k,hk,ik⟩ := grid.1.2.2 i hi
    obtain_dep ⟨r,_,ir⟩ := bf.1.2.2 i hi
    obtain_dep ⟨s,_,is⟩ := bg.1.2.2 i hi
    obtain ⟨R,R₀,R₁,hR,hu,b₀,b₁⟩ := split i k r s ik ir is
    have Rw : M.MemberSubset R w := fun a ha => (hw.isOrdinal kp).transitive k hk a ((hR a).mp ha).1
    have h₀ := (pow R₀).mpr (fun a ha => Rw a ((hu a).mpr (.inl ha)))
    have h₁ := (pow R₁).mpr (fun a ha => Rw a ((hu a).mpr (.inr ha)))
    obtain_dep ⟨Q,q⟩ := pairs.total R₀ R₁
    exact ⟨Q,(prod Q).mpr ⟨R₀,h₀,R₁,h₁,q⟩,
      (read i Q).mpr ⟨k,r,s,R,R₀,R₁,ik,ir,is,hR,hu,b₀,b₁,q⟩⟩)
  obtainₛ Y,hY := ⟪p ∈ X | splitLeftPoint_sat_l(J,p)⟫
  obtainₛ V,hV := ⟪p ∈ X | splitRightPoint_sat_l(J,p)⟫
  have chosen i (hi : M.mem i w) : ∃ Q k r s R R₀ R₁,
      Entry_d M i Q J ∧ Entry_d M i k K ∧ Entry_d M i r f ∧ Entry_d M i s g ∧
      DyadicSection_d M X k i R ∧ M.IsUnionOfTwo R R₀ R₁ ∧
      M.CardinalLessOrEqual pairs R₀ r ∧ M.CardinalLessOrEqual pairs R₁ s ∧ KPair_d M Q R₀ R₁ := by
    obtain_dep ⟨Q,_,iq⟩ := fn.2.2 i hi
    obtain ⟨k,r,s,R,R₀,R₁,ik,ir,is,hR,hu,b₀,b₁,q⟩ := (read i Q).mp (law i Q iq)
    exact ⟨Q,k,r,s,R,R₀,R₁,iq,ik,ir,is,hR,hu,b₀,b₁,q⟩
  have cover : M.IsUnionOfTwo X Y V := by
    intro p
    constructor
    · intro px
      obtain ⟨i,hi,k,a,ik,ak,pa⟩ := (grid.2.2 p).mp (sub p px)
      obtain ⟨Q,k',r,s,R,R₀,R₁,iq,ik',ir,is,hR,hu,b₀,b₁,q⟩ := chosen i hi
      have eq := grid.1.1.2 i k' k ik' ik
      subst k'
      have aR := (hR a).mpr ⟨ak,p,px,pa⟩
      exact ((hu a).mp aR).elim
        (fun h => .inl ((hY p).mpr ⟨px,i,a,Q,R₀,R₁,pa,iq,q,h⟩))
        (fun h => .inr ((hV p).mpr ⟨px,i,a,Q,R₀,R₁,pa,iq,q,h⟩))
    · exact fun h => h.elim (fun h => ((hY p).mp h).1) (fun h => ((hV p).mp h).1)
  have left : DyadicSmall_d pairs w K W Y := by
    refine ⟨fun p hp => sub p ((hY p).mp hp).1,f,bf,bf.1,fun i k r ik ir => ?_⟩
    obtain ⟨Q,k',r',s,R,R₀,R₁,iq,ik',ir',is,hR,hu,b₀,b₁,q⟩ := chosen i (grid.1.input_mem_of_pairMember ik)
    have ek := grid.1.1.2 i k' k ik' ik
    have er := bf.1.1.2 i r' r ir' ir
    subst k'
    subst r'
    refine ⟨R₀,fun a => ⟨?_ ,?_⟩,b₀⟩
    · intro h
      obtain ⟨ak,p,px,pa⟩ := (hR a).mp ((hu a).mpr (.inl h))
      exact ⟨ak,p,(hY p).mpr ⟨px,i,a,Q,R₀,R₁,pa,iq,q,h⟩,pa⟩
    · rintro ⟨_,p,py,pa⟩
      obtain ⟨_,i',a',Q',R₀',R₁',pa',iq',q',h⟩ := (hY p).mp py
      obtain ⟨ei,ea⟩ := kpair_injective_l M pa' pa
      subst i'
      subst a'
      have eq := fn.1.2 i Q' Q iq' iq
      subst Q'
      have eq := (kpair_injective_l M q' q).1
      exact eq ▸ h
  have right : DyadicSmall_d pairs w K W V := by
    refine ⟨fun p hp => sub p ((hV p).mp hp).1,g,bg,bg.1,fun i k s ik is => ?_⟩
    obtain ⟨Q,k',r,s',R,R₀,R₁,iq,ik',ir,is',hR,hu,b₀,b₁,q⟩ := chosen i (grid.1.input_mem_of_pairMember ik)
    have ek := grid.1.1.2 i k' k ik' ik
    have es := bg.1.1.2 i s' s is' is
    subst k'
    subst s'
    refine ⟨R₁,fun a => ⟨?_ ,?_⟩,b₁⟩
    · intro h
      obtain ⟨ak,p,px,pa⟩ := (hR a).mp ((hu a).mpr (.inr h))
      exact ⟨ak,p,(hV p).mpr ⟨px,i,a,Q,R₀,R₁,pa,iq,q,h⟩,pa⟩
    · rintro ⟨_,p,pv,pa⟩
      obtain ⟨_,i',a',Q',R₀',R₁',pa',iq',q',h⟩ := (hV p).mp pv
      obtain ⟨ei,ea⟩ := kpair_injective_l M pa' pa
      subst i'
      subst a'
      have eq := fn.1.2 i Q' Q iq' iq
      subst Q'
      have eq := (kpair_injective_l M q' q).2
      exact eq ▸ h
  exact dyadic_small_union Z hw grid cover left right

/-- A subset of only internally finitely many rows is internally finite.
The finite-fibre theorem is applied to the actual projection graph. -/
theorem dyadic_bounded_rows_finite {t : M.Domain} (hw : M.IsOmega w) (ht : M.mem t w)
    (grid : DyadicGrid_d pairs w K W) (sub : M.MemberSubset X W)
    (head : ∀ p i a, M.mem p X → KPair_d M p i a → M.mem i t) : Finite_d pairs w X := by
  classical
  apply Classical.byContradiction
  intro inf
  obtainₛ A,hA := ⟪i ∈ t | ∃ p ∈ X, ∃ a, kpair_sat_l(p,i,a)⟫
  obtainₛ F,fn,law := ⟪p ∈ X ↦ i ∈ A | ∃ a, kpair_sat_l(p,i,a)⟫ using pairs
  case total =>
    intro p hp
    obtain ⟨i,a,hi,aw,pa⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p (sub p hp)
    exact ⟨i,a,pa⟩
  case unique =>
    rintro p _ i j ⟨a,pa⟩ ⟨b,pb⟩
    exact (kpair_injective_l M pa pb).1
  case bound =>
    rintro p i px ⟨a,pa⟩
    exact (hA i).mpr ⟨head p i a px pa,p,px,a,pa⟩
  have onto : M.IsSetSurjectiveOnto pairs F X A := by
    intro i hi
    obtain ⟨_,p,px,a,pa⟩ := (hA i).mp hi
    exact ⟨p,px,(law p i).mpr ⟨px,a,pa⟩⟩
  have hfin : Finite_d pairs w A := ⟨t,ht,CantorMass.inc Z (fun i hi => ((hA i).mp hi).1)⟩
  have fibers i V (ia : M.mem i A) (fiber : ∀ p, M.mem p V ↔ M.mem p X ∧ Entry_d M p i F) :
      Finite_d pairs w V := by
    obtain_dep ⟨k,hk,ik⟩ := grid.1.2.2 i ((hw.isOrdinal kp).transitive t ht i ((hA i).mp ia).1)
    obtainₛ G,gn,read := ⟪p ∈ V ↦ a ∈ k | kpair_sat_l(p,i,a)⟫ using pairs
    case total =>
      intro p pv
      exact ((law p i).mp ((fiber p).mp pv).2).2
    case unique =>
      intro p _ a b pa pb
      exact (kpair_injective_l M pa pb).2
    case bound =>
      intro p a pv pa
      have px := ((fiber p).mp pv).1
      obtain ⟨j,hj,l,b,jl,bk,pb⟩ := (grid.2.2 p).mp (sub p px)
      obtain ⟨ej,eb⟩ := kpair_injective_l M pb pa
      subst j
      subst b
      exact grid.1.1.2 i l k jl ik ▸ bk
    exact ⟨k,hk,G,gn,fun p q a pa qa => kpair_unique_l M Z.1 ((read p a).mp pa).2 ((read q a).mp qa).2⟩
  obtain ⟨H,hH⟩ := ZFC.finite_fiber_card_l pairs Z hw inf fn onto fibers
  obtain ⟨J,hJ⟩ := (show M.Equinumerous pairs X A from ⟨H,hH⟩).symm zf pairs
  exact inf (ZF.finite_image_l pairs zf hw hfin hJ.1.1 hJ.2)

/-- The same receiver only needs the pointwise split past one internal
finite prefix. All earlier rows are one actual finite subset; neither
standardness nor a fixed external cutoff is assumed. -/
theorem dyadic_small_of_eventually_row_split (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (sub : M.MemberSubset X W) (bf : DyadicBudget_d pairs w f) (bg : DyadicBudget_d pairs w g)
    {t : M.Domain} (ht : M.mem t w)
    (split : ∀ i, M.mem i w → ¬ M.mem i t → ∀ k r s,
      Entry_d M i k K → Entry_d M i r f → Entry_d M i s g →
      ∃ R R₀ R₁, DyadicSection_d M X k i R ∧ M.IsUnionOfTwo R R₀ R₁ ∧
        M.CardinalLessOrEqual pairs R₀ r ∧ M.CardinalLessOrEqual pairs R₁ s) :
    DyadicSmall_d pairs w K W X := by
  classical
  obtainₛ H,hH := ⟪p ∈ X | ∃ i ∈ t, ∃ a, kpair_sat_l(p,i,a)⟫
  obtainₛ T,hT := ⟪p ∈ X | ¬ ∃ i ∈ t, ∃ a, kpair_sat_l(p,i,a)⟫
  have hs : M.MemberSubset H W := fun p hp => sub p ((hH p).mp hp).1
  have ts : M.MemberSubset T W := fun p hp => sub p ((hT p).mp hp).1
  have cover : M.IsUnionOfTwo X H T := by
    intro p
    exact ⟨fun px => if h : ∃ i, M.mem i t ∧ ∃ a, KPair_d M p i a then
      .inl ((hH p).mpr ⟨px,h⟩) else .inr ((hT p).mpr ⟨px,h⟩),
      fun h => h.elim (fun z => ((hH p).mp z).1) (fun z => ((hT p).mp z).1)⟩
  have fin := dyadic_bounded_rows_finite Z hw ht grid hs (by
    intro p i a hp pa
    obtain ⟨_,j,jt,b,pb⟩ := (hH p).mp hp
    exact (kpair_injective_l M pb pa).1 ▸ jt)
  have smallH := dyadic_small_finite Z (K:=K) hw hs fin
  have smallT : DyadicSmall_d pairs w K W T := by
    apply dyadic_small_of_row_split Z hw grid ts bf bg
    intro i k r s ik ir is
    by_cases it : M.mem i t
    · obtain_dep ⟨o,empty⟩ := KP.exists_empty kp
      have hsec a : M.mem a o ↔ M.mem a k ∧ ∃ p, M.mem p T ∧ KPair_d M p i a :=
        ⟨fun h => (empty a h).elim,fun ⟨_,p,pt,pa⟩ => (((hT p).mp pt).2 ⟨i,it,a,pa⟩).elim⟩
      exact ⟨o,o,o,hsec,fun a => ⟨Or.inl,fun h => h.elim id id⟩,
        CantorMass.inc Z (fun a ha => (empty a ha).elim),CantorMass.inc Z (fun a ha => (empty a ha).elim)⟩
    · obtain ⟨R,R₀,R₁,hR,hu,b₀,b₁⟩ := split i (grid.1.input_mem_of_pairMember ik) it k r s ik ir is
      have eq a : M.mem a k ∧ (∃ p, M.mem p X ∧ KPair_d M p i a) ↔
          M.mem a k ∧ (∃ p, M.mem p T ∧ KPair_d M p i a) := by
        constructor
        · rintro ⟨ak,p,px,pa⟩
          exact ⟨ak,p,(hT p).mpr ⟨px,fun ⟨j,jt,b,pb⟩ => it ((kpair_injective_l M pb pa).1 ▸ jt)⟩,pa⟩
        · rintro ⟨ak,p,pt,pa⟩
          exact ⟨ak,p,((hT p).mp pt).1,pa⟩
      exact ⟨R,R₀,R₁,fun a => (hR a).trans (eq a),hu,b₀,b₁⟩
  exact dyadic_small_union Z hw grid cover smallH smallT

end Formalizations.MeetingMADNegativeInner
