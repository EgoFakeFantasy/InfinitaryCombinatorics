import Formalizations.MeetingMADNegativeInner.PersistentActors

/-!
# Internal positive pseudointersection of a countable chain

All selected points are an actual triangular table in the model.
The first n+1 persistent actors are met at every row n, past n and
past the finite-prefix cutoffs. Earlier rows have an internally finite
image, exactly the finite-error requirement.
-/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Combinatorics

universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate GridChoice_d / gridChoice_m (L J F p x) in M :=
  ⟪∃ n j, kpair_sat_l(p,n,j) ∧ j ⊆ n ∧ n ∈ x ∧
    (∀ a, entry_sat_l(j,a,F) → x ∈ a) ∧
    ∀ Y ∈ L, ∀ i, entry_sat_l(Y,i,J) →
      (i ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(i,n)) → x ∈ Y⟫

variable {w A L : M.Domain}

theoremₛ positive_countable_tower (hw : M.IsOmega w)
    (fam : MadFamily_d pairs w A) (size : M.CardinalLessOrEqual pairs L w)
    (positive : ∀ Y, M.mem Y L → Positive_d pairs w A Y)
    (linear : ∀ Y, M.mem Y L → ∀ V, M.mem V L →
      TailSub_d M w Y V ∨ TailSub_d M w V Y) :
    ∃ B, Positive_d pairs w A B ∧ ∀ Y, M.mem Y L → TailSub_d M w B Y := by
  by_cases hL : ∃ Y, M.mem Y L
  · obtain_dep ⟨H,ph,large⟩ := persistent_support_infinite Z hw fam size positive linear
    obtain_dep ⟨F,injF⟩ := large
    obtain_dep ⟨J,injJ⟩ := size
    obtainₛ P,prod := ⟪w × w⟫ using pairs
    obtainₛ D,dom := ⟪p ∈ P | ∃ n j, kpair_sat_l(p,n,j) ∧
      j ⊆ n⟫
    let ρ := (((Definable.nilEnv L).push L).push J).push F
    let φ : BinarySchema 3 := { code := closedₛ gridChoice_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have read p x : φ.denote ρ p x ↔ GridChoice_d M L J F p x :=
      readₛ gridChoice_sat_l M Z.1 ((ρ.push p).push x)
        (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    obtain_dep ⟨G,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := D) (Y := w) (by
      intro p dp
      obtain_dep ⟨pp,n,j,pair,jn⟩ := (dom p).mp dp
      obtain_dep ⟨n',hn,j',hj,code⟩ := (prod p).mp pp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair code
      obtain_dep ⟨a,ah,ja⟩ := injF.1.2.2 j hj
      have meet := ((ph a).mp ah).2
      obtain_dep ⟨V,big,va,tail⟩ := clipped_tower Z hw ⟨J,injJ⟩ hL
        (fun Y hy => (positive Y hy).1) linear meet
      obtain_dep ⟨t,ht,cut⟩ := finite_prefix_cut Z hw injJ tail big.1 hn
      obtain_dep ⟨b,hb,nb,tb⟩ := above_two Z hw hn ht
      obtain_dep ⟨x,xv,bx⟩ := big.2 b hb
      have tr := ((hw.isOrdinal kp).mem (big.1 x xv)).transitive b bx
      refine ⟨x,big.1 x xv,(read p x).mpr ⟨n,j,pair,jn,tr n nb,
        fun a' ja' => (injF.1.1.2 j a a' ja ja') ▸ va x xv,
        fun Y hy i yi below => cut Y i hy yi below x xv (tr t tb)⟩⟩)
    obtain_dep ⟨B,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
    have sb : M.MemberSubset B w := fun x hx =>
      ((ran x).mp hx).elim (fun _ px => fn.output_mem_of_pairMember px)
    have spec p x (px : Entry_d M p x G) : GridChoice_d M L J F p x :=
      (read p x).mp (pick p x px)
    have fit n (hn : M.mem n w) j (hj : M.mem j w)
        (le : M.mem j n ∨ j=n) :
        ∃ p, KPair_d M p n j ∧ M.mem p D := by
      obtain_dep ⟨p,pair⟩ := pairs.total n j
      have sub : M.MemberSubset j n := le.elim ((hw.isOrdinal kp).mem hn).transitive.memberSubset
        (fun h => h ▸ fun _ hx => hx)
      exact ⟨p,pair,(dom p).mpr ⟨(prod p).mpr ⟨n,hn,j,hj,pair⟩,n,j,pair,sub⟩⟩
    have hit j a (ja : Entry_d M j a F) : MeetsInf_d M w B a := by
      intro i hi
      have hj := injF.1.input_mem_of_pairMember ja
      obtain_dep ⟨n,hn,in',jn⟩ := above_two Z hw hi hj
      obtain_dep ⟨p,pair,hp⟩ := fit n hn j hj (.inl jn)
      obtain_dep ⟨x,xw,px⟩ := fn.2.2 p hp
      obtain_dep ⟨n',j',code,_,nx,xa,_⟩ := spec p x px
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair code
      exact ⟨x,(ran x).mpr ⟨p,px⟩,xa a ja,
        ((hw.isOrdinal kp).mem xw).transitive n nx i in'⟩
    obtain_dep ⟨S,specS⟩ := positive_support Z hw fam sb
    have image : M.IsSetInjectionFromTo pairs F w S := by
      refine ⟨⟨injF.1.1,injF.1.2.1,?_⟩,injF.2⟩
      intro j hj
      obtain_dep ⟨a,ah,ja⟩ := injF.1.2.2 j hj
      exact ⟨a,(specS.1 a).mpr ⟨((ph a).mp ah).1,hit j a ja⟩,ja⟩
    refine ⟨B,(specS.2).mpr (not_finite_of_omega_injection Z hw ⟨F,image⟩),?_⟩
    intro Y hy
    obtain_dep ⟨i,hi,yi⟩ := injJ.1.2.2 Y hy
    obtainₛ Q,smallProd := ⟪i × i⟫ using pairs
    have finiteQ := ZF.finite_product_l pairs zf hw
      (show Finite_d pairs w i from ⟨i,hi,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩)
      (show Finite_d pairs w i from ⟨i,hi,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩)
      smallProd
    obtainₛ D₀,subDom := ⟪p ∈ D | p ∈ Q⟫
    have finD : Finite_d pairs w D₀ := ZF.finite_subset_l pairs zf finiteQ
      (fun p hp => ((subDom p).mp hp).2)
    obtainₛ B₀,subRan := ⟪x ∈ B | ∃ p ∈ D₀, entry_sat_l(p,x,G)⟫
    have hRan x : M.mem x B₀ ↔ ∃ p, M.mem p D₀ ∧ Entry_d M p x G := by
      refine ⟨fun h => ((subRan x).mp h).2,?_⟩
      rintro ⟨p,hp,px⟩
      exact (subRan x).mpr ⟨(ran x).mpr ⟨p,px⟩,p,hp,px⟩
    let η := (Definable.nilEnv G).push G
    let ψ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
    have read' p x : ψ.denote η p x ↔ Entry_d M p x G :=
      readₛ entry_sat_l M Z.1 ((η.push p).push x) (.bound 1) .newest (.bound 2)
    have finB : Finite_d pairs w B₀ := ZF.finite_defined_image_l pairs zf hw finD ψ η
      (by
        intro p hp
        obtain_dep ⟨x,_,px⟩ := fn.2.2 p ((subDom p).mp hp).1
        exact ⟨x,(read' p x).mpr px⟩)
      (fun p hp x y px py => fn.1.2 p x y ((read' p x).mp px) ((read' p y).mp py))
      (fun x => (hRan x).trans (exists_congr (fun p => and_congr_right' (read' p x).symm)))
    have sb₀ : M.MemberSubset B₀ w := fun x hx => sb x ((subRan x).mp hx).1
    obtain_dep ⟨t,ht,bound⟩ := (fe_fin_iff_bound_l pairs zf hw sb₀).mp finB
    refine ⟨t,ht,fun x hx tx => ?_⟩
    obtain_dep ⟨p,px⟩ := (ran x).mp hx
    have pd := fn.input_mem_of_pairMember px
    obtain_dep ⟨n,j,pair,jn,_,_,all⟩ := spec p x px
    obtain_dep ⟨n',hn,j',hj,code⟩ := (prod p).mp ((dom p).mp pd).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair code
    rcases (hw.isOrdinal kp).wellOrder.linear.compare i hi n hn with eq | lt | gt
    · exact all Y hy i yi (.inr (Z.1.eq_of_same_members i n eq))
    · exact all Y hy i yi (.inl lt)
    · have ji : M.mem j i := by
        rcases (hw.isOrdinal kp).wellOrder.linear.compare j hj n hn with eq | lt | ng
        · exact (Z.1.eq_of_same_members j n eq).symm ▸ gt
        · exact ((hw.isOrdinal kp).mem hi).transitive n gt j lt
        · exact (KP.mem_irrefl_d kp n (jn n ng)).elim
      have pq := (smallProd p).mpr ⟨n,gt,j,ji,pair⟩
      have xB₀ := (hRan x).mpr ⟨p,(subDom p).mpr ⟨pd,pq⟩,px⟩
      exact (KP.mem_irrefl_d kp x (((hw.isOrdinal kp).mem (sb x hx)).transitive t tx x
        (bound x xB₀))).elim
  · refine ⟨w,?_ ,fun Y hy => (hL ⟨Y,hy⟩).elim⟩
    have sub : M.MemberSubset w w := fun _ h => h
    have sup : Support_d M w A w A := by
      intro a
      constructor
      · intro ha
        refine ⟨ha,fun i hi => ?_⟩
        obtain_dep ⟨m,ma,im⟩ := (fam.2.1 a ha).2 i hi
        exact ⟨m,(fam.2.1 a ha).1 m ma,ma,im⟩
      · exact And.left
    exact ⟨sub,fun small => not_finite_of_omega_injection Z hw fam.1
      ((ideal_small_iff_finite_support Z hw fam sub sup).mp small)⟩

#print axioms positive_countable_tower
end Formalizations.MeetingMADNegativeInner
