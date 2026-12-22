import Formalizations.UniversalNull.Main

/-! Borel hulls for arbitrary sets, without a measurability assumption on the set. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
variable {w P X D f Y : M.Domain}

section
variable (J : kpair_convention_l.Interpretation M)

/-- Use closed complements as the chosen values, so the countable
union in the definition of a sigma algebra applies directly. -/
set_predicate Outside_d / outside_m (w P X i V) in M using J :=
  ⟪∃ O, CantorMass.open_sat_l(w,P,O) ∧ CantorMass.light_sat_l(w,P,i,O) ∧
    X ⊆ O ∧ ∀ x, x ∈ V ↔ x ∈ P ∧ x ∉ O⟫

set_predicate Outer_d / outer_m (w P X) in M using J :=
  ⟪X ⊆ P ∧ ∀ D f, chart_sat_l(w,P,D,f) →
    ∃ B T, X ⊆ B ∧ borel_sat_l(w,P,B) ∧ pre_sat_l(D,f,B,T) ∧ CantorMass.null_sat_l(w,P,T)⟫

set_predicate HullLaw_d / hullLaw_m () bound in M using J :=
  ⟪∀ w P, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    ∀ X, universal_sat_l(w,P,X) ↔ Outer_d(w,P,X)⟫
end

theoremₛ complement (h : Borel_d pairs w P X)
    (spec : ∀ x, M.mem x Y ↔ M.mem x P ∧ ¬ M.mem x X) :
    Borel_d pairs w P Y :=
  ⟨fun x hx => ((spec x).mp hx).1,fun I s => s.2.1 X (h.2 I s) Y spec⟩

theoremₛ borel_hull (h : CantorMass.Null_d pairs w P X) :
    ∃ B, M.MemberSubset X B ∧ Borel_d pairs w P B ∧ CantorMass.Null_d pairs w P B := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  let ρ := (((Definable.nilEnv w).push w).push P).push X
  let φ : BinarySchema 3 := {
    code := closedₛ outside_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i V : φ.denote ρ i V ↔ Outside_d pairs w P X i V :=
    readₛ outside_sat_l pairs Z.1 ((ρ.push i).push V)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := Q) (by
    intro i hi
    obtain_dep ⟨O,op,sm,sub⟩ := h.2 i hi
    obtainₛ V,v := ⟪x ∈ P | x ∉ O⟫
    exact ⟨V,(pq V).mpr (fun x hx => ((v x).mp hx).1),(rel i V).mpr ⟨O,op,sm,sub,v⟩⟩)
  obtainₛ R,ran := ⟪ranₛ(G)⟫
  obtainₛ U,un := ⟪⋃R⟫
  obtainₛ B,cut := ⟪x ∈ P | x ∉ U⟫
  have sub : M.MemberSubset B P := fun x hx => ((cut x).mp hx).1
  refine ⟨B,?_,⟨sub,?_⟩,sub,?_⟩
  · intro x hx
    apply (cut x).mpr
    refine ⟨h.1 x hx,?_⟩
    intro bad
    obtain_dep ⟨V,hv,e⟩ := (un x).mp bad
    obtain_dep ⟨i,iv⟩ := (ran V).mp hv
    obtain_dep ⟨O,_,_,inc,v⟩ := (rel i V).mp (law i V iv)
    exact ((v x).mp e).2 (inc x hx)
  · intro I s
    refine s.2.1 U (s.2.2 R ?_ (family_size Z fn ran) U un) B cut
    intro V hv
    obtain_dep ⟨i,iv⟩ := (ran V).mp hv
    obtain_dep ⟨O,op,_,_,v⟩ := (rel i V).mp (law i V iv)
    exact s.2.1 O (s.1 O op) V v
  intro i hi
  obtain_dep ⟨V,_,iv⟩ := fn.2.2 i hi
  obtain_dep ⟨O,op,sm,_,v⟩ := (rel i V).mp (law i V iv)
  refine ⟨O,op,sm,?_⟩
  intro x hx
  obtain ⟨xp,out⟩ := (cut x).mp hx
  exact Classical.byContradiction fun miss =>
    out ((un x).mpr ⟨V,(ran V).mpr ⟨i,iv⟩,(v x).mpr ⟨xp,miss⟩⟩)

/-- If B covers the preimage, the complement of f[P \\ B] covers X.
Entries of f already ensure that their sources are in D. -/
theoremₛ lift_hull (sub : M.MemberSubset X P) (ch : Chart_d pairs w P D f)
    (pre : Pre_d M D f X Y) (null : CantorMass.Null_d pairs w P Y) :
    ∃ A T, M.MemberSubset X A ∧ Borel_d pairs w P A ∧
      Pre_d M D f A T ∧ CantorMass.Null_d pairs w P T := by
  obtain_dep ⟨B,inc,borel,small⟩ := borel_hull Z null
  obtainₛ V,v := ⟪y ∈ P | y ∉ B⟫
  obtainₛ W,e := ⟪x ∈ P | ∃ y ∈ V, entry_sat_l(y,x,f)⟫
  have img : Borel_d pairs w P W := by
    apply ch.2.2.2.2 V (complement Z borel v) W
    intro x
    refine (e x).trans ⟨And.right,?_⟩
    rintro ⟨y,hy,yx⟩
    exact ⟨ch.2.2.1.1.output_mem_of_pairMember yx,y,hy,yx⟩
  obtainₛ A,a := ⟪x ∈ P | x ∉ W⟫
  obtain_dep ⟨T,t⟩ := pre_exists Z D f A
  refine ⟨A,T,?_,complement Z img a,t,CantorMass.null_sub Z small ?_⟩
  · intro x hx
    apply (a x).mpr
    refine ⟨sub x hx,?_⟩
    intro bad
    obtain_dep ⟨_,y,hy,yx⟩ := (e x).mp bad
    exact ((v y).mp hy).2 (inc y ((pre y).mpr
      ⟨ch.2.2.1.1.input_mem_of_pairMember yx,x,hx,yx⟩))
  intro y hy
  obtain_dep ⟨hd,x,hx,yx⟩ := (t y).mp hy
  obtain ⟨xp,out⟩ := (a x).mp hx
  exact Classical.byContradiction fun miss =>
    out ((e x).mpr ⟨xp,y,(v y).mpr ⟨ch.1.1 y hd,miss⟩,yx⟩)


theoremₛ identity_chart (hw : M.IsOmega w) (power : M.IsPowerSetOf P w) :
    ∃ f, Chart_d pairs w P P f ∧ ∀ X, M.MemberSubset X P → Pre_d M P f X X := by
  obtainₛ f,fn,read := ⟪x ∈ P ↦ y ∈ P | x = y⟫ using pairs
  have idpre (X) (sub : M.MemberSubset X P) : Pre_d M P f X X := by
    intro x
    constructor
    · intro hx
      exact ⟨sub x hx,x,hx,(read x x).mpr ⟨sub x hx,rfl⟩⟩
    rintro ⟨_,y,hy,e⟩
    exact ((read x y).mp e).2.symm ▸ hy
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  have op : CantorMass.Open_d M w P P :=
    ⟨fun _ h => h,fun _ _ => ⟨o,ho,fun _ h _ => h⟩⟩
  have small : CantorMass.Null_d pairs w P o :=
    CantorMass.countable Z hw power (fun x hx => (empty x hx).elim)
      (CantorMass.inc Z (fun x hx => (empty x hx).elim))
  refine ⟨f,⟨⟨fun _ h => h,fun _ s => s.1 P op⟩,⟨o,small,fun _ h no => (no h).elim⟩,
    ⟨fn,fun x y z e h => ((read x z).mp e).2.trans ((read y z).mp h).2.symm⟩,?_,?_⟩,idpre⟩
  · intro A B borel spec
    have eq := Z.1.eq_of_same_members B A fun x => (spec x).trans (idpre A borel.1 x).symm
    exact eq.symm ▸ borel
  intro A borel B img
  have eq : B = A := by
    apply Z.1.eq_of_same_members
    intro x
    refine (img x).trans ⟨?_,fun hx => ⟨x,hx,(read x x).mpr ⟨borel.1 x hx,rfl⟩⟩⟩
    rintro ⟨y,hy,e⟩
    exact ((read y x).mp e).2 ▸ hy
  exact eq.symm ▸ borel

theoremₛ hull_law : HullLaw_d pairs := by
  intro w P hw power X
  constructor
  · intro h
    refine ⟨h.1.1,?_⟩
    intro D f ch
    obtain_dep ⟨Y,pre⟩ := pre_exists Z D f X
    exact lift_hull Z h.1.1 ch pre (h.2 D f ch Y pre)
  rintro ⟨sub,h⟩
  have pull D f (ch : Chart_d pairs w P D f) Y (pre : Pre_d M D f X Y) :
      CantorMass.Null_d pairs w P Y := by
    obtain_dep ⟨B,T,inc,_,t,null⟩ := h D f ch
    apply CantorMass.null_sub Z null
    intro y hy
    obtain_dep ⟨hd,x,hx,yx⟩ := (pre y).mp hy
    exact (t y).mpr ⟨hd,x,inc x hx,yx⟩
  obtain_dep ⟨f,ch,idpre⟩ := identity_chart Z hw power
  exact ⟨pull P f ch X (idpre X sub),pull⟩

def hullLaw : Sentence := ⟨hullLaw_m,hullLaw_m_freeClosed⟩

theoremₛ derives_hullLaw : Derives ZFC hullLaw := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (hullLaw_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (hull_law z)

end InfinitaryCombinatorics.Formalizations.UniversalNull
