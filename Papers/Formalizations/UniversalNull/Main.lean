import CantorNumbers
import CantorMeasurable
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! Pulling sets back under internal Borel injections on conull domains.
All sets, functions, countable families and null covers are internal. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "card" => M.CardinalLessOrEqual pairs

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Sigma_d / sigma_m (w P I) in M using J :=
  ⟪(∀ U, CantorMass.open_sat_l(w,P,U) → U ∈ I) ∧
    (∀ X ∈ I, ∀ Y, (∀ x, x ∈ Y ↔ x ∈ P ∧ x ∉ X) → Y ∈ I) ∧
    ∀ A, A ⊆ I → Formula.satisfies_cardinalLessOrEqual_iff(A,w) →
      ∀ U, Formula.satisfies_isUnion_iff(U,A) → U ∈ I⟫

set_predicate Borel_d / borel_m (w P X) in M using J :=
  ⟪X ⊆ P ∧ ∀ I, Sigma_d(w,P,I) → X ∈ I⟫

variable (M : Structure.{u}) in
set_predicate Pre_d / pre_m (D f X Y) in M :=
  ⟪∀ y, y ∈ Y ↔ y ∈ D ∧ ∃ x ∈ X, entry_sat_l(y,x,f)⟫

/-- The probability is the pushforward of fair coin on D. Both directions
of Borel transport are stated explicitly, also for the whole domain. -/
set_predicate Chart_d / chart_m (w P D f) in M using J :=
  ⟪Borel_d(w,P,D) ∧ (∃ N, CantorMass.null_sat_l(w,P,N) ∧ ∀ x ∈ P, x ∉ D → x ∈ N) ∧
    Formula.satisfies_isInjectionFromTo_iff(f,D,P) ∧
    (∀ X Y, Borel_d(w,P,X) → pre_sat_l(D,f,X,Y) → Borel_d(w,P,Y)) ∧
    (∀ Y, Borel_d(w,P,Y) → ∀ X, (∀ x, x ∈ X ↔ ∃ y ∈ Y, entry_sat_l(y,x,f)) →
      Borel_d(w,P,X))⟫

set_predicate Universal_d / universal_m (w P X) in M using J :=
  ⟪CantorMass.null_sat_l(w,P,X) ∧ ∀ D f, Chart_d(w,P,D,f) →
    ∀ Y, pre_sat_l(D,f,X,Y) → CantorMass.null_sat_l(w,P,Y)⟫

set_predicate Trace_d / trace_m (w P a k) in M using J :=
  ⟪∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,a) →
    (∀ X ∈ F, CantorMass.null_sat_l(w,P,X)) →
    ∀ U, (∀ x ∈ U, ∃ X ∈ F, x ∈ X) →
      Formula.satisfies_cardinalLessOrEqual_iff(U,k) → CantorMass.null_sat_l(w,P,U)⟫

end

variable {w P X Y D f F U a k : M.Domain}

theoremₛ pre_size (inj : M.IsSetInjectionFromTo pairs f D P)
    (pre : Pre_d M D f X Y) : card Y X := by
  obtainₛ g,fn,read := ⟪y ∈ Y ↦ x ∈ X | entry_sat_l(y,x,f)⟫ using pairs
  case total =>
    intro y hy
    obtain_dep ⟨x,_,h⟩ := ((pre y).mp hy).2
    exact ⟨x,h⟩
  case unique =>
    exact fun y _ x t => inj.1.1.2 y x t
  case bound =>
    intro y x hy e
    obtain_dep ⟨t,ht,yt⟩ := ((pre y).mp hy).2
    exact inj.1.1.2 y t x yt e ▸ ht
  exact ⟨g,fn,fun y z x e h => inj.2 y z x ((read y x).mp e).2 ((read z x).mp h).2⟩

theoremₛ family_size {g Q R : M.Domain} (fn : M.IsSetFunctionFromTo pairs g F Q)
    (ran : ∀ Y, M.mem Y R ↔ ∃ X, Entry_d M X Y g) : card R F := by
  refine ZFC.surjection_bound_l pairs Z ⟨fn.1,fn.2.1,?_⟩ ?_
  · intro X hx
    obtain_dep ⟨Y,_,xy⟩ := fn.2.2 X hx
    exact ⟨Y,(ran Y).mpr ⟨X,xy⟩,xy⟩
  intro Y hy
  obtain_dep ⟨X,xy⟩ := (ran Y).mp hy
  exact ⟨X,fn.input_mem_of_pairMember xy,xy⟩

theoremₛ pre_family (D f : M.Domain) (size : card F a) :
    ∃ R, card R a ∧ (∀ Y, M.mem Y R → ∃ X, M.mem X F ∧ Pre_d M D f X Y) ∧
      ∀ X, M.mem X F → ∃ Y, M.mem Y R ∧ Pre_d M D f X Y := by
  obtainₛ Q,pq := ⟪𝒫(D)⟫
  obtainₛ g,fn,read := ⟪X ∈ F ↦ Y ∈ Q | pre_sat_l(D,f,X,Y)⟫ using pairs
  case total =>
    intro X _
    obtainₛ Y,cut := ⟪y ∈ D | ∃ x ∈ X, entry_sat_l(y,x,f)⟫
    exact ⟨Y,cut⟩
  case unique =>
    intro X _ Y T b c
    exact Z.1.eq_of_same_members _ _ fun y => (b y).trans (c y).symm
  case bound =>
    intro X Y _ b
    exact (pq Y).mpr fun y hy => ((b y).mp hy).1
  obtainₛ R,ran := ⟪ranₛ(g)⟫
  refine ⟨R,CantorMass.trans Z (family_size Z fn ran) size,?_,?_⟩
  · intro Y hy
    obtain_dep ⟨X,xy⟩ := (ran Y).mp hy
    exact ⟨X,(read X Y).mp xy⟩
  intro X hx
  obtain_dep ⟨Y,_,xy⟩ := fn.2.2 X hx
  exact ⟨Y,(ran Y).mpr ⟨X,xy⟩,((read X Y).mp xy).2⟩

/-- Pull back the whole family by one chart, keeping its internal size bound. -/
theoremₛ pull_family (ch : Chart_d pairs w P D f) (size : card F a)
    (small : ∀ X, M.mem X F → Universal_d pairs w P X) :
    ∃ R, card R a ∧ (∀ Y, M.mem Y R → CantorMass.Null_d pairs w P Y) ∧
      ∀ X, M.mem X F → ∃ Y, M.mem Y R ∧ Pre_d M D f X Y := by
  obtain_dep ⟨R,b,fromX,toY⟩ := pre_family Z D f size
  refine ⟨R,b,?_,toY⟩
  intro Y hy
  obtain_dep ⟨X,hx,pre⟩ := fromX Y hy
  exact (small X hx).2 D f ch Y pre

theoremₛ transfer (trace : Trace_d pairs w P a k)
    (size : card F a) (small : ∀ X, M.mem X F → Universal_d pairs w P X)
    (un : M.IsUnionOf U F) (bound : card U k) : Universal_d pairs w P U := by
  refine ⟨trace F size (fun X hx => (small X hx).1) U (fun x => (un x).mp) bound,?_⟩
  intro D f ch Y pre
  obtain_dep ⟨R,rs,rn,read⟩ := pull_family Z ch size small
  apply trace R rs rn Y _ (CantorMass.trans Z (pre_size Z ch.2.2.1 pre) bound)
  intro y hy
  obtain_dep ⟨yd,x,hx,e⟩ := (pre y).mp hy
  obtain_dep ⟨X,hX,h⟩ := (un x).mp hx
  obtain_dep ⟨V,hv,v⟩ := read X hX
  exact ⟨V,hv,(v y).mpr ⟨yd,x,h,e⟩⟩

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Detect_d / detect_m (w P k) in M using J :=
  ⟪∀ X, X ⊆ P → ¬ Formula.satisfies_cardinalLessOrEqual_iff(X,k) →
    ∃ Y D f T, Y ⊆ X ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y,k) ∧
    Chart_d(w,P,D,f) ∧ pre_sat_l(D,f,Y,T) ∧ ¬ CantorMass.null_sat_l(w,P,T)⟫

set_predicate Break_d / break_m (w P F) in M using J :=
  ⟪(∀ X ∈ F, Universal_d(w,P,X)) ∧
    ∃ U, Formula.satisfies_isUnion_iff(U,F) ∧ ¬ Universal_d(w,P,U)⟫

set_predicate Add_d / add_m (w P k) in M using J :=
  ⟪Formula.satisfies_isCardinal_iff(k) ∧
    (∃ F, Formula.satisfies_cardinalLessOrEqual_iff(F,k) ∧ Break_d(w,P,F)) ∧
    ∀ i ∈ k, ∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,i) → ¬ Break_d(w,P,F)⟫

set_predicate Cover_d / cover_m (w P F) in M using J :=
  ⟪(∀ X ∈ F, Universal_d(w,P,X)) ∧ ∀ x ∈ P, ∃ X ∈ F, x ∈ X⟫

set_predicate Cov_d / cov_m (w P c) in M using J :=
  ⟪Formula.satisfies_isCardinal_iff(c) ∧
    (∃ F, Formula.satisfies_cardinalLessOrEqual_iff(F,c) ∧ Cover_d(w,P,F)) ∧
    ∀ i ∈ c, ∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,i) → ¬ Cover_d(w,P,F)⟫

set_predicate Inputs_d / inputs_m (w P a k c) in M using J :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    Formula.satisfies_isCardinalSuccessor_iff(a,w) ∧ Formula.satisfies_isCardinalSuccessor_iff(k,a) ∧
    Formula.satisfies_isCardinalSuccessor_iff(c,k) ∧ Formula.satisfies_isCardinalOf_iff(c,P) ∧
    Trace_d(w,P,a,k) ∧ Detect_d(w,P,k) ∧
    (∃ X, Formula.satisfies_cardinalLessOrEqual_iff(X,k) ∧ CantorMass.positive_sat_l(w,P,X)) ∧
    ∃ F, Formula.satisfies_cardinalLessOrEqual_iff(F,a) ∧ CantorMass.unbounded_sat_l(w,P,F)⟫

set_predicate Values_d / values_m (w P a k c) in M using J :=
  ⟪CantorMass.add_sat_l(w,P,a) ∧ Add_d(w,P,k) ∧ CantorMass.non_sat_l(w,P,k) ∧
    Cov_d(w,P,c) ∧ a ∈ k ∧ k ∈ c⟫

set_predicate Reduction_d / reduction_m () bound in M using J :=
  ⟪∀ w P a k c, Inputs_d(w,P,a,k,c) → Values_d(w,P,a,k,c)⟫

end

include Z in
theoremₛ pre_exists (D f X : M.Domain) : ∃ Y, Pre_d M D f X Y := by
  obtainₛ Y,cut := ⟪y ∈ D | ∃ x ∈ X, entry_sat_l(y,x,f)⟫
  exact ⟨Y,cut⟩

theoremₛ hereditary (h : Universal_d pairs w P U) (sub : M.MemberSubset X U) :
    Universal_d pairs w P X := by
  refine ⟨CantorMass.null_sub Z h.1 sub,?_⟩
  intro D f ch Y pre
  obtain_dep ⟨V,v⟩ := pre_exists Z D f U
  apply CantorMass.null_sub Z (h.2 D f ch V v)
  intro y hy
  obtain_dep ⟨hd,x,hx,e⟩ := (pre y).mp hy
  exact (v y).mpr ⟨hd,x,sub x hx,e⟩

theoremₛ size_bound (detect : Detect_d pairs w P k) (h : Universal_d pairs w P X) :
    card X k := by
  apply Classical.byContradiction
  intro bad
  obtain_dep ⟨Y,D,f,T,sub,_,ch,pre,out⟩ := detect X h.1.1 bad
  exact out ((hereditary Z h sub).2 D f ch T pre)

theoremₛ countable (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (sub : M.MemberSubset X P) (size : card X w) : Universal_d pairs w P X := by
  refine ⟨CantorMass.countable Z hw power sub size,?_⟩
  intro D f ch Y pre
  exact CantorMass.countable Z hw power (fun y hy => ch.1.1 y ((pre y).mp hy).1)
    (CantorMass.trans Z (pre_size Z ch.2.2.1 pre) size)

theoremₛ points (hw : M.IsOmega w) (power : M.IsPowerSetOf P w) (sub : M.MemberSubset X P) :
    ∃ F, card F X ∧ (∀ Y, M.mem Y F → Universal_d pairs w P Y) ∧ M.IsUnionOf X F := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ g,fn,read := ⟪x ∈ X ↦ Y ∈ Q | ∀ y, y ∈ Y ↔ y = x⟫ using pairs
  case total =>
    intro x _
    obtainₛ Y,h := ⟪{x}⟫
    exact ⟨Y,h⟩
  case unique =>
    intro x _ A B a b
    exact Z.1.eq_of_same_members _ _ fun y => (a y).trans (b y).symm
  case bound =>
    intro x Y hx b
    exact (pq Y).mpr fun y hy => ((b y).mp hy).symm ▸ sub x hx
  obtainₛ F,ran := ⟪ranₛ(g)⟫
  refine ⟨F,family_size Z fn ran,?_,?_⟩
  · intro Y hy
    obtain_dep ⟨x,e⟩ := (ran Y).mp hy
    obtain ⟨hx,h⟩ := (read x Y).mp e
    refine ⟨CantorMass.singleton Z hw power (sub x hx) (fun y => (h y).mp),?_⟩
    intro D f ch T pre
    by_cases ex : ∃ t, M.mem t T
    · obtain_dep ⟨t,ht⟩ := ex
      have hit y (e : M.mem y T) : Entry_d M y x f := by
        obtain_dep ⟨_,z,hz,yz⟩ := (pre y).mp e
        exact (h z).mp hz ▸ yz
      exact CantorMass.singleton Z hw power (ch.1.1 t ((pre t).mp ht).1)
        (fun y e => ch.2.2.1.2 y t x (hit y e) (hit t ht))
    exact CantorMass.null_sub Z (CantorMass.singleton Z hw power (sub x hx)
      (X := Y) (fun y => (h y).mp)) (fun y e => (ex ⟨y,e⟩).elim)
  intro x
  constructor
  · intro hx
    obtain_dep ⟨Y,_,e⟩ := fn.2.2 x hx
    exact ⟨Y,(ran Y).mpr ⟨x,e⟩,(((read x Y).mp e).2 x).mpr rfl⟩
  rintro ⟨Y,hy,xy⟩
  obtain_dep ⟨z,e⟩ := (ran Y).mp hy
  obtain ⟨hz,h⟩ := (read z Y).mp e
  exact ((h x).mp xy).symm ▸ hz

variable {c : M.Domain}

/-- The small-set test is applied to an internal union. In particular
its family and the tested chart need not come from an earlier model. -/
theoremₛ small_union (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal pairs w k)
    (ak : card a k) (trace : Trace_d pairs w P a k) (detect : Detect_d pairs w P k)
    (size : card F a) (small : ∀ X, M.mem X F → Universal_d pairs w P X)
    (un : M.IsUnionOf U F) : Universal_d pairs w P U :=
  transfer Z trace size small un (ZFC.infinite_union_l pairs Z hw inf
    (CantorMass.trans Z size ak) un (fun X hx => size_bound Z detect (small X hx)))

theoremₛ small_points (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (trace : Trace_d pairs w P a k) (ak : card a k)
    (sub : M.MemberSubset X P) (size : card X a) : Universal_d pairs w P X := by
  obtain_dep ⟨F,b,small,un⟩ := points Z hw power sub
  exact transfer Z trace (CantorMass.trans Z b size) small un (CantorMass.trans Z size ak)

theoremₛ reduce : Reduction_d pairs := by
  intro w P a k c h
  obtain ⟨hw,power,sa,sk,sc,hc,trace,detect,pos,br⟩ := h
  have ak : card a k := CantorMass.inc Z (sk.1.1.transitive.memberSubset sk.2.1)
  have wk : card w k := CantorMass.trans Z
    (CantorMass.inc Z (sa.1.1.transitive.memberSubset sa.2.1)) ak
  have inf : M.IsInfiniteCardinal pairs w k := ⟨sk.1,wk⟩
  have add : CantorMass.Add_d pairs w P a := by
    refine ⟨sa.1,br,?_⟩
    intro i hi F size bad
    obtainₛ U,un := ⟪⋃F⟫
    exact (CantorMass.union_iff Z bad.1 un).mp bad
      (CantorMass.countable_union Z hw power
        (CantorMass.trans Z size (ZF.cardinal_succ_bound_l pairs zf sa hi))
        bad.1 (fun x => (un x).mp))
  have non : CantorMass.Non_d pairs w P k := by
    refine ⟨sk.1,pos,?_⟩
    intro i hi X size bad
    obtain ⟨sub,no⟩ := (CantorMass.positive_iff Z).mp bad
    exact no (small_points Z hw power trace ak sub
      (CantorMass.trans Z size (ZF.cardinal_succ_bound_l pairs zf sk hi))).1
  have addU : Add_d pairs w P k := by
    refine ⟨sk.1,?_,?_⟩
    · obtain_dep ⟨X,s,hx⟩ := pos
      obtain ⟨sub,no⟩ := (CantorMass.positive_iff Z).mp hx
      obtain_dep ⟨F,b,small,un⟩ := points Z hw power sub
      exact ⟨F,CantorMass.trans Z b s,small,X,un,fun h => no h.1⟩
    intro i hi F size bad
    obtain_dep ⟨small,U,un,no⟩ := bad
    exact no (small_union Z hw inf ak trace detect
      (CantorMass.trans Z size (ZF.cardinal_succ_bound_l pairs zf sk hi)) small un)
  have covU : Cov_d pairs w P c := by
    refine ⟨sc.1,?_,?_⟩
    · obtain_dep ⟨F,b,small,un⟩ := points Z hw power (X := P) (fun _ h => h)
      obtain_dep ⟨g,bij⟩ := hc.2.symm zf pairs
      exact ⟨F,CantorMass.trans Z b ⟨g,bij.1⟩,small,fun x => (un x).mp⟩
    intro i hi F size cov
    have un : M.IsUnionOf P F := by
      intro x
      refine ⟨cov.2 x,?_⟩
      rintro ⟨X,hx,h⟩
      exact (cov.1 X hx).1.1 x h
    have pk := ZFC.infinite_union_l pairs Z hw inf
      (CantorMass.trans Z size (ZF.cardinal_succ_bound_l pairs zf sc hi)) un
      (fun X hx => size_bound Z detect (cov.1 X hx))
    obtain_dep ⟨g,bij⟩ := hc.2
    exact ZF.cardinal_not_le_member_l pairs zf sc.1 sc.2.1
      (CantorMass.trans Z ⟨g,bij.1⟩ pk)
  exact ⟨add,addU,non,covU,sk.2.1,sc.2.1⟩

def reduction : Sentence := ⟨reduction_m,reduction_m_freeClosed⟩

theoremₛ derives_reduction : Derives ZFC reduction := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (reduction_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (reduce z)

end InfinitaryCombinatorics.Formalizations.UniversalNull
