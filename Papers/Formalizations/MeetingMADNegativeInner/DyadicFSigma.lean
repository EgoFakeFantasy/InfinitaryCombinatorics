import Formalizations.MeetingMADNegativeInner.DyadicProperIdeal
import Formalizations.MeetingMADNegativeInner.DyadicKatetovSentence

/-! The actual topological consequence of the fixed dyadic Katetov
reduction: its pullback is an admissible Fσ ideal on the model's ω.
Closedness is expressed by actual finite cylinders of the Cantor space;
the Fσ witnessing sequence is one actual internal function. -/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (M : Structure.{u}) in
set_predicate CantorPrefixAgree_d / cantorPrefixAgree_m (t X Y) in M :=
  ⟪∀ a ∈ t, a ∈ X ↔ a ∈ Y⟫

variable (M : Structure.{u}) in
set_predicate NativeCantorClosed_d / nativeCantorClosed_m (w L) in M :=
  ⟪(∀ X ∈ L, X ⊆ w) ∧ ∀ X, X ⊆ w →
    (∀ t ∈ w, ∃ Y ∈ L, cantorPrefixAgree_sat_l(t,X,Y)) → X ∈ L⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NativeCantorFSigma_d / nativeCantorFSigma_m (w J) in M using I :=
  ⟪∃ P Q F, Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isPowerSet_iff(Q,P) ∧
    Formula.satisfies_isFunctionFromTo_iff(F,w,Q) ∧
    (∀ b L, entry_sat_l(b,L,F) → nativeCantorClosed_sat_l(w,L)) ∧
    ∀ X, X ∈ J ↔ ∃ b ∈ w, ∃ L, entry_sat_l(b,L,F) ∧ X ∈ L⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SourceBoundAt_d / sourceBoundAt_m (w b Y) in M using I :=
  ⟪∀ n ∈ w, ∃ T P H, sourceMass_sat_l(Y,n,T) ∧ Formula.satisfies_isPowerSet_iff(P,n) ∧
    Formula.satisfies_isCartesianProduct_iff(H,b,P) ∧ Formula.satisfies_cardinalLessOrEqual_iff(T,H)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PullbackBound_d / pullbackBound_m (w W h b X) in M using I :=
  ⟪X ⊆ w ∧ ∃ Y, dyadicPreimage_sat_l(W,h,X,Y) ∧ sourceBoundAt_sat_l(w,b,Y)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PullbackBoundFamily_d / pullbackBoundFamily_m (w W h b L) in M using I :=
  ⟪∀ X, X ∈ L ↔ pullbackBound_sat_l(w,W,h,b,X)⟫

variable {w K W h X Y b : M.Domain}

/-- The pullback budget is exactly a countable union of its uniform
bound classes. No external choice of a finite bound is used. -/
theorem preimage_small_iff_bound (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (sub : M.MemberSubset X w) : DyadicPreimageSmall_d pairs w K W h X ↔
      ∃ b, M.mem b w ∧ PullbackBound_d pairs w W h b X := by
  constructor
  · rintro ⟨Y,pre,small⟩
    obtain ⟨b,bw,bound⟩ := (dyadic_small_iff_source_budget Z hw grid small.1).mp small
    exact ⟨b,bw,sub,Y,pre,bound⟩
  · rintro ⟨b,bw,_,Y,pre,bound⟩
    exact ⟨Y,pre,(dyadic_small_iff_source_budget Z hw grid (fun p hp => ((pre p).mp hp).1)).mpr ⟨b,bw,bound⟩⟩

/-- All h-values in any finite prefix of the source grid lie in one
actual finite initial segment of the target natural numbers. -/
theorem dyadic_head_image_bound {n : M.Domain} (hw : M.IsOmega w) (hn : M.mem n w)
    (grid : DyadicGrid_d pairs w K W) (map : M.IsSetFunctionFromTo pairs h W w) :
    ∃ t, M.mem t w ∧ ∀ p i a z, M.mem p W → M.mem i n → KPair_d M p i a →
      Entry_d M p z h → M.mem z t := by
  obtainₛ Q,hQ := ⟪p ∈ W | ∃ i ∈ n, ∃ a, kpair_sat_l(p,i,a)⟫
  have qW : M.MemberSubset Q W := fun p hp => ((hQ p).mp hp).1
  have fin := dyadic_bounded_rows_finite Z hw hn grid qW (by
    intro p i a pq pa
    obtain ⟨_,j,jn,b,pb⟩ := (hQ p).mp pq
    exact (kpair_injective_l M pb pa).1 ▸ jn)
  obtainₛ R,hR := ⟪z ∈ w | ∃ p ∈ Q, entry_sat_l(p,z,h)⟫
  obtainₛ F,fn,law := ⟪p ∈ Q ↦ z ∈ R | entry_sat_l(p,z,h)⟫ using pairs
  case total =>
    intro p pq
    obtain ⟨z,zw,pz⟩ := map.2.2 p (qW p pq)
    exact ⟨z,pz⟩
  case unique =>
    intro p _ x y px py
    exact map.1.2 p x y px py
  case bound =>
    intro p z pq pz
    exact (hR z).mpr ⟨map.output_mem_of_pairMember pz,p,pq,pz⟩
  have onto : M.IsSetSurjectiveOnto pairs F Q R := by
    intro z zr
    obtain ⟨_,p,pq,pz⟩ := (hR z).mp zr
    exact ⟨p,pq,(law p z).mpr ⟨pq,pz⟩⟩
  have Rfin := ZF.finite_image_l pairs zf hw fin fn onto
  obtain ⟨t,tw,Rt⟩ := ZF.finite_nat_bound_l pairs zf hw Rfin (fun z hz => ((hR z).mp hz).1)
  exact ⟨t,tw,fun p i a z pw hin pa pz => Rt z ((hR z).mpr ⟨map.output_mem_of_pairMember pz,
    p,(hQ p).mpr ⟨pw,i,hin,a,pa⟩,pz⟩)⟩

/-- Agreement in the target cylinder covering the image of a whole
finite source prefix gives literal equality of all its preimage tokens. -/
theorem pullback_mass_agreement {n t X' Y' T : M.Domain}
    (map : M.IsSetFunctionFromTo pairs h W w)
    (head : ∀ p i a z, M.mem p W → M.mem i n → KPair_d M p i a → Entry_d M p z h → M.mem z t)
    (agree : CantorPrefixAgree_d M t X X')
    (pre : DyadicPreimage_d M W h X Y) (pre' : DyadicPreimage_d M W h X' Y') :
    SourceMass_d M Y n T ↔ SourceMass_d M Y' n T := by
  have token p : SourceToken_d M Y n p ↔ SourceToken_d M Y' n p := by
    constructor
    · rintro ⟨i,in',a,B,q,⟨s,sy,sa⟩,bn,bl,aq,iq⟩
      obtain ⟨sw,z,zx,sz⟩ := (pre s).mp sy
      have sy' := (pre' s).mpr ⟨sw,z,(agree z (head s i a z sw in' sa sz)).mp zx,sz⟩
      exact ⟨i,in',a,B,q,⟨s,sy',sa⟩,bn,bl,aq,iq⟩
    · rintro ⟨i,in',a,B,q,⟨s,sy,sa⟩,bn,bl,aq,iq⟩
      obtain ⟨sw,z,zx,sz⟩ := (pre' s).mp sy
      have sy' := (pre s).mpr ⟨sw,z,(agree z (head s i a z sw in' sa sz)).mpr zx,sz⟩
      exact ⟨i,in',a,B,q,⟨s,sy',sa⟩,bn,bl,aq,iq⟩
  exact ⟨fun h p => (h p).trans (token p),fun h p => (h p).trans (token p).symm⟩

/-- A uniform pullback bound defines a literally closed class in the
model's Cantor space: each numerator is determined by a finite prefix. -/
theorem pullback_bound_family_closed (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (map : M.IsSetFunctionFromTo pairs h W w) {L : M.Domain}
    (law : PullbackBoundFamily_d pairs w W h b L) : NativeCantorClosed_d M w L := by
  refine ⟨fun X hx => ((law X).mp hx).1,fun X sub approx => ?_⟩
  obtain ⟨Y,pre⟩ := dyadic_preimage_exists Z W h X
  apply (law X).mpr
  refine ⟨sub,Y,pre,fun n hn => ?_⟩
  obtain ⟨t,tw,head⟩ := dyadic_head_image_bound Z hw hn grid map
  obtain ⟨X',xL,agree⟩ := approx t tw
  obtain ⟨_,Y',pre',bound⟩ := (law X').mp xL
  obtain ⟨T,P,H,mass,pow,prod,le⟩ := bound n hn
  exact ⟨T,P,H,(pullback_mass_agreement Z map head agree pre pre').mpr mass,pow,prod,le⟩

/-- The actual uniform-bound classes together with the countable family
of all of them are genuine internal sets. -/
theorem pullback_fsigma (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (map : M.IsSetFunctionFromTo pairs h W w) {J : M.Domain}
    (mem : ∀ X, M.mem X J ↔ M.MemberSubset X w ∧ DyadicPreimageSmall_d pairs w K W h X) :
    NativeCantorFSigma_d pairs w J := by
  obtain_dep ⟨P,powP⟩ := ZF.exists_powerSet zf w
  obtain_dep ⟨Q,powQ⟩ := ZF.exists_powerSet zf P
  let ρ := (((Definable.nilEnv w).push w).push W).push h
  let φ : BinarySchema 3 := {code := closedₛ pullbackBoundFamily_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read b L : φ.denote ρ b L ↔ PullbackBoundFamily_d pairs w W h b L :=
    readₛ pullbackBoundFamily_sat_l pairs Z.1 ((ρ.push b).push L) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,book⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X:=w) (Y:=Q) (by
    intro b bw
    obtainₛ L,law := ⟪X ∈ P | pullbackBound_sat_l(w,W,h,b,X)⟫ using pairs
    exact ⟨L,(powQ L).mpr (fun X hx => ((law X).mp hx).1),
      (read b L).mpr (fun X => ⟨fun hx => ((law X).mp hx).2,fun h => (law X).mpr ⟨(powP X).mpr h.1,h⟩⟩)⟩)
  refine ⟨P,Q,F,powP,powQ,fn,fun b L bL => pullback_bound_family_closed Z hw grid map ((read b L).mp (book b L bL)),?_⟩
  intro X
  constructor
  · intro xJ
    obtain ⟨sub,small⟩ := (mem X).mp xJ
    obtain ⟨b,bw,bound⟩ := (preimage_small_iff_bound Z hw grid sub).mp small
    obtain_dep ⟨L,_,bL⟩ := fn.2.2 b bw
    exact ⟨b,bw,L,bL,((read b L).mp (book b L bL) X).mpr bound⟩
  · rintro ⟨b,bw,L,bL,xL⟩
    have bound := ((read b L).mp (book b L bL) X).mp xL
    exact (mem X).mpr ⟨bound.1,(preimage_small_iff_bound Z hw grid bound.1).mpr ⟨b,bw,bound⟩⟩

end Formalizations.MeetingMADNegativeInner
