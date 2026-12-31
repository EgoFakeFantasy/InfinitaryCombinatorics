import InfinitaryCombinatorics.Constructible
import InfinitaryCombinatorics.Principles.SpecialTree
import InfinitaryCombinatorics.Principles.DiamondClubSaturation
import InfinitaryCombinatorics.PCF.Reflection
import Checks.Print
import Checks.Names.Constructible
import JensenMorassTwoNames
import JensenPrincipleNames

/-! Public consumers of the constructibility bridge. -/
open Cardinal Ordinal Set InfinitaryCombinatorics
open InfinitaryCombinatorics.Constructible.Universe

universe u
variable {κ : Cardinal.{u}}

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.Morass.statement) :=
  Jensen.Morass.statement_in_L_derives

example {α : Ordinal.{u}} (h : RegularInL α) :
    ∃ θ, SuccessorInL α θ ∧ Constructible.NativeMorass inner α θ :=
  h.morass

example {α θ : Ordinal.{u}} (h : RegularInL α) (t : SuccessorInL α θ) :
    Constructible.NativeMorass inner α θ :=
  morass_in_L h t

-- The reverse translation keeps the code and the maps on their domains.
example {α θ : Ordinal.{u}} (h : RegularInL α) (t : SuccessorInL α θ)
    {D : L.{u}.Domain} (N : MorassDiagram (Order.succ α).ToType θ.ToType)
    (C : Constructible.Chart inner D (Order.succ α) θ) (p : C.Presents N)
    (d : C.Dimensions) :
    Jensen.Morass.Simplified_d (Jensen.Square.pairs innerZF) (inner.val α) (inner.val θ) D :=
  (Constructible.simplified_code_iff h.base t.lt.le).mpr ⟨N,C,p,d⟩

-- Here the native size axioms already determine every row width.
example {D : L.{u}.Domain}
    {N : MorassDiagram (Order.succ κ.ord).ToType (Order.succ κ).ord.ToType}
    (s : N.Simplified κ)
    (C : Constructible.Chart inner D (Order.succ κ.ord) (Order.succ κ).ord)
    (p : C.Presents N) :
    Jensen.Morass.Simplified_d (Jensen.Square.pairs innerZF)
      (inner.val κ.ord) (inner.val (Order.succ κ).ord) D :=
  (simplified_native_iff s.uncountable s.regular
    (RegularInL.of_cardinal s.uncountable s.regular).base).mpr ⟨N,s,C,p⟩

example (unc : ℵ₀ < κ) (reg : κ.IsRegular) :
    ∃ θ : Ordinal.{u}, θ ≤ (Order.succ κ).ord ∧ SuccessorInL κ.ord θ ∧
      Constructible.NativeMorass inner κ.ord θ :=
  morass_at_cardinal unc reg

example (unc : ℵ₀ < κ) (reg : κ.IsRegular)
    (agree : SuccessorInL κ.ord (Order.succ κ).ord) :
    ∃ N : MorassDiagram (Order.succ κ.ord).ToType (Order.succ κ).ord.ToType,
      N.Simplified κ ∧ (N.tree ⊤).Kurepa :=
  kurepa_of_successor unc reg agree

example (all : AllConstructible.{u}) (unc : ℵ₀ < κ) (reg : κ.IsRegular) :
    ∃ N : MorassDiagram (Order.succ κ.ord).ToType (Order.succ κ).ord.ToType,
      N.Simplified κ ∧ (N.tree ⊤).Kurepa :=
  simplified_morass_of_all all unc reg

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.Morass.longChain) :=
  Jensen.Morass.longChain_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.Morass.lowerDiagram) :=
  Jensen.Morass.lowerDiagram_in_L_derives

example {α : Ordinal.{u}} (h : RegularInL α) :
    ∃ D, Constructible.NativeLower inner α D := by
  obtain ⟨D,d,_⟩ := native_lower h (inner.val α) (inner.val α)
  exact ⟨D,d⟩

open YesMetaZFC.SetTheory.InnerModel in
example {α θ : Ordinal.{u}} (h : RegularInL α) (t : SuccessorInL α θ)
    {a b : θ.ToType} (ab : a < b) :
    ∃ δ < α, ∃ f : δ.ToType ↪o θ.ToType, a ∈ Set.range f ∧
      IsGreatest (Set.range f) b ∧ L_d (M := V) (injection f.toEmbedding) := by
  obtain ⟨R,r⟩ := label_family h t
  obtain ⟨i,cap⟩ := r.captures ab
  obtain ⟨C,cof,_,read⟩ := r.at_endpoint b
  obtain ⟨j,jc,l⟩ := cof i
  obtain ⟨δ,d,f,g,F,m,p,e⟩ := read j jc
  exact ⟨δ,d,f,cap j l F m f p g,g,e ▸ F.property⟩

example {α θ : Ordinal.{u}} (h : RegularInL α) (t : SuccessorInL α θ) :
    ∃ R, LabelFamily α θ R ∧ BoundedDomains α θ R :=
  bounded_label_family h t

example {α θ : Ordinal.{u}} (h : RegularInL α) (t : SuccessorInL α θ) :
    ∃ R, LabelFamily α θ R ∧ CommonPrefixes α θ R ∧ BoundedDomains α θ R :=
  prefix_label_family h t

open YesMetaZFC.SetTheory.InnerModel in
example {α θ : Ordinal.{u}} (h : RegularInL α) (t : SuccessorInL α θ) :
    ∃ R, LabelFamily α θ R ∧ InitialFactors α θ R ∧
      Jensen.Morass.InitialMaps_d (inner.val α) (inner.val θ) R := by
  obtain ⟨R,r,_,_,a⟩ := initial_label_family h t
  exact ⟨R,r,a,r.initial_iff.mp a⟩

open YesMetaZFC.SetTheory.InnerModel in
example {α θ : Ordinal.{u}} (h : RegularInL α) (t : SuccessorInL α θ) :
    ∃ R, LabelFamily α θ R ∧ InitialFactors α θ R ∧ CoordinateFactors α θ R ∧
      Jensen.Morass.CoordinateAgreement_d (inner.val α) (inner.val θ) R := by
  obtain ⟨R,r,_,_,a,c⟩ := coordinate_label_family h t
  exact ⟨R,r,a,c,r.coordinate_iff.mp c⟩

example : V.{u}.SatisfiesSentence (Jensen.Thinning.inL Jensen.Morass.statement) ↔
    ∀ α θ : Ordinal.{u}, RegularInL α → SuccessorInL α θ →
      Constructible.NativeMorass inner α θ :=
  native_morass_in_L_iff

open Jensen.Morass in
example {α θ : Ordinal.{u}} (h : RegularInL α) (t : SuccessorInL α θ)
    {D Q : L.{u}.Domain} (d : Diagram_d D (inner.val α))
    (w : NarrowLevels_d D (inner.val α) (inner.val α)) (s : Straighten_d D (inner.val α))
    (c : Chain_d D (inner.val α) Q)
    (large : ¬ L.CardinalLessOrEqual (Jensen.Square.pairs innerZF) Q (inner.val α)) :
    ∃ N : MorassDiagram (Order.succ α).ToType θ.ToType,
      ∃ B, ∃ C : Constructible.Chart inner B (Order.succ α) θ, C.Presents N ∧ C.Dimensions :=
  Constructible.native_iff_realized.mpr (native_of_chain h t d w s c large)

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.Square.outcomeStatement :=
  Jensen.Square.outcome_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.Square.statement) :=
  Jensen.Square.square_in_L_derives

open YesMetaZFC.SetTheory.InnerModel in
example : ∀ α θ : Ordinal.{u}, InfiniteCardinalInL α → SuccessorInL α θ →
    ∃ C : θ.ToType → Set θ.ToType, L_d (M := V) (sequence C) ∧
      CoherentClubs C ∧ ∀ x ∈ PcfProject.StrictLimitPoints univ, typeLT (C x) ≤ α :=
  fun _ _ => square_in_L

example : ∃ θ : Ordinal.{u}, θ ≤ (Order.succ ℵ₀).ord ∧
    SuccessorInL (ℵ₀ : Cardinal.{u}).ord θ ∧ SquareInL (ℵ₀ : Cardinal.{u}).ord θ :=
  square_at_cardinal le_rfl

example : ∃ θ : Ordinal.{u}, θ ≤ (Order.succ (aleph omega0)).ord ∧
    SuccessorInL (aleph omega0).ord θ ∧ SquareInL (aleph omega0).ord θ :=
  square_at_cardinal (aleph0_le_aleph _)

example (h : AllConstructible.{u}) (hk : ℵ₀ ≤ κ) :
    ∃ T : LevelTree (Order.succ κ).ord.ToType
        (WalkSystem.Label κ (Order.succ κ).ord.ToType),
      T.Special ∧ T.Aronszajn ∧ ¬ T.ChainCondition :=
  ((jensenSquare_of_all h hk).weak hk).special_aronszajn hk

example (hk : ℵ₀ ≤ κ) (ht : SuccessorInL κ.ord (Order.succ κ).ord) :
    ∃ T : Set (Order.succ κ).ord.ToType, Stationary T ∧ Nonreflecting T ∧
      ∃ M, MAD M ∧ ∀ x ∈ T, ∃ f, LadderAt f x ∧ range f ∈ M :=
  (jensenSquare_of_successor hk ht).ladder_mad hk

example (hk : ℵ₀ ≤ κ) (ht : TreeProperty (Order.succ κ).ord.ToType) :
    ∃ θ : Ordinal.{u}, κ.ord < θ ∧ θ < (Order.succ κ).ord ∧
      SuccessorInL κ.ord θ ∧ SquareInL κ.ord θ ∧ θ.card = κ := by
  obtain ⟨t,l,b,h,s,_⟩ := drop_of_not_square hk (fun j => ht.not_weakSquare hk (j.weak hk))
  exact ⟨t,l,b,h,s,h.smaller.mp b⟩

open PCF in
example {I : Type u} [LinearOrder I] {a : I → Cardinal.{u}}
    (F : TailScale a (Point (Order.succ κ))) (ha : Factors a κ)
    (hk : ℵ₀ ≤ κ) (ht : SuccessorInL κ.ord (Order.succ κ).ord) : GoodScale F.seq :=
  F.good_of_weakSquare ha hk ((jensenSquare_of_successor hk ht).weak hk)

open PCF YesMetaZFC.SetTheory.InnerModel in
example {I : Type u} [LinearOrder I] {a : I → Cardinal.{u}}
    (F : TailScale a (Point (Order.succ κ))) (ha : Factors a κ)
    (hk : ℵ₀ ≤ κ) (h : BadScale F.seq) :
    ∃ θ : Ordinal.{u}, SuccessorInL κ.ord θ ∧
      ∃ e : θ.ToType ≃ κ.ord.ToType, ¬ L_d (M := V) (injection e.toEmbedding) := by
  obtain ⟨t,_,_,s,_,c⟩ := drop_of_not_square hk fun j => F.bad_not_weakSquare ha hk h (j.weak hk)
  exact ⟨t,s,c⟩

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example (h : SuccessorInL κ.ord (Order.succ κ).ord) : JensenSquare κ := by
  have a := agreement_iff_native.mp
    (FirstOrderSemantics.sound_l zf.{u} Jensen.Square.agreement_derives) κ.ord
  rw [card_ord] at a
  exact a h

open YesMetaZFC.SetTheory.InnerModel in
example (κ : Cardinal.{u}) :
    ∃ δ : Ordinal.{u}, κ.ord < δ ∧ SuccessorInL κ.ord δ ∧ SquareInL κ.ord δ ∧
      (δ = (Order.succ κ).ord ∨ (δ < (Order.succ κ).ord ∧ δ.card = κ ∧
        ∀ f : δ.ToType ↪ κ.ord.ToType, ¬ L_d (M := V) (injection f))) :=
  by simpa only [Outcome,card_ord] using successor_alternatives κ.ord

example : ∃ θ : Ordinal.{u}, (0 : Cardinal.{u}).ord < θ ∧
    θ ≤ (Order.succ (0 : Cardinal.{u})).ord ∧
    SuccessorInL (0 : Cardinal.{u}).ord θ ∧ SquareInL (0 : Cardinal.{u}).ord θ :=
  square_for_every_cardinal 0

#print axioms Jensen.Morass.statement_derives
#print axioms Jensen.Morass.statement_in_L_derives
#print axioms Constructible.simplified_code_iff
#print axioms RegularInL.morass
#print axioms native_morass_iff
#print axioms simplified_native_iff
#print axioms morass_in_L
#print axioms morass_at_cardinal
#print axioms simplified_morass_of_successor
#print axioms kurepa_of_successor
#print axioms simplified_morass_of_all
#print axioms native_morass_in_L_iff
#print axioms native_of_chain
#print axioms native_lower
#print axioms native_of_prescriptions
#print axioms Constructible.Ordinals.represents_iff
#print axioms Constructible.Ordinals.Represents.product_iff
#print axioms label_family
#print axioms LabelFamily.at_endpoint
#print axioms LabelFamily.captures
#print axioms native_of_pair_maps
#print axioms LabelFamily.bounded_iff
#print axioms bounded_label_family
#print axioms LabelFamily.prefix_iff
#print axioms prefix_label_family
#print axioms LabelFamily.initial_iff
#print axioms initial_label_family
#print axioms LabelFamily.coordinate_iff
#print axioms coordinate_label_family

/-! Relativized guessing, including singular predecessors. -/

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.Diamond.statement) :=
  Jensen.Diamond.statement_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.DiamondPlus.statement) :=
  Jensen.DiamondPlus.statement_in_L_derives

example (hk : ℵ₀ ≤ κ) :
    ∃ θ : Ordinal.{u}, θ ≤ (Order.succ κ).ord ∧ SuccessorInL κ.ord θ ∧
      SquareInL κ.ord θ ∧ DiamondPlusInL θ ∧ DiamondStarInL θ :=
  square_with_diamondPlus_at_cardinal hk

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example (vl : V.{u}.SatisfiesSentence Axioms.vl_axiom)
    (hk : ℵ₀ ≤ κ) {S : Set (Order.succ κ).ord.ToType} (stat : Stationary S) :
    DiamondPlusOn S :=
  (diamondPlus_of_V_eq_L vl hk).restrict stat (subset_univ S)

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.StrongGuessing.statement) :=
  Jensen.StrongGuessing.statement_in_L_derives

example (hk : ℵ₀ < κ) :
    ∃ θ : Ordinal.{u}, θ ≤ (Order.succ κ).ord ∧ SuccessorInL κ.ord θ ∧
      OstaszewskiInL κ.ord θ :=
  ostaszewski_at_cardinal hk

example (hk : ℵ₀ < κ) (ch : 2 ^ κ = Order.succ κ) (sq : JensenSquare κ) :
    StrongGuessing.OstaszewskiSquare κ :=
  ostaszewski_from_ZFC hk ch sq

#print axioms Jensen.StrongGuessing.localStatement_derives
#print axioms Jensen.StrongGuessing.statement_derives
#print axioms Jensen.StrongGuessing.statement_in_L_derives
#print axioms StrongGuessing.ostaszewski_of_square
#print axioms StrongGuessing.ostaszewski_iff_square
#print axioms ostaszewski_in_L
#print axioms ostaszewski_at_cardinal
#print axioms ostaszewski_from_ZFC
#print axioms ostaszewski_from_ZFL

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.fill := Jensen.MorassTwo.fill_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example :
    Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.boundedStatement) ↔
      Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.statement) :=
  Jensen.MorassTwo.bounded_in_L_derives_iff

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.prepare) :=
  Jensen.MorassTwo.prepare_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.levelCompletion) :=
  Jensen.MorassTwo.levelCompletion_in_L_derives

open Jensen.MorassTwo in
example {α β γ : Ordinal.{u}} (h : RegularInL α) (s : SuccessorInL α β)
    (t : SuccessorInL β γ) :
    ∃ V D : L.{u}.Domain, ∃ B : Constructible.Chart inner V (Order.succ α) β, ∃ g : B.Laws,
      ∃ C : Constructible.Chart inner D (Order.succ β) γ, ∃ a : C.Laws,
        MorassTwo.Prepared (B.native g) ⊤ ∧ MorassTwo.Prepared (C.native a) ⊤ ∧
        MorassTwo.Short (C.native a) ⊤ ∧ Copies_d (inner.val α) V D := by
  obtain ⟨V,D,B,g,C,a,_,_,_,p,q,w,c,_⟩ := prepared_pair h s t
  exact ⟨V,D,B,g,C,a,p,q,w,c⟩

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.widthSeparation :=
  Jensen.MorassTwo.widthSeparation_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.blocked) :=
  Jensen.MorassTwo.blocked_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.towerStep :=
  Jensen.MorassTwo.towerStep_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.finiteTowers) :=
  Jensen.MorassTwo.finiteTowers_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.continuous :=
  Jensen.MorassTwo.continuous_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.continuous) :=
  Jensen.MorassTwo.continuous_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.longTowers :=
  Jensen.MorassTwo.longTowers_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.longTowers) :=
  Jensen.MorassTwo.longTowers_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.levelProjection :=
  Jensen.MorassTwo.levelProjection_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.levelProjection) :=
  Jensen.MorassTwo.levelProjection_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.projectionLaw :=
  Jensen.MorassTwo.projectionLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.spansLaw :=
  Jensen.MorassTwo.spansLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.pivotLaw :=
  Jensen.MorassTwo.pivotLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.extendAll) :=
  Jensen.MorassTwo.extendAll_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.spineLaw :=
  Jensen.MorassTwo.spineLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.spineLaw) :=
  Jensen.MorassTwo.spineLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.suffixLaw :=
  Jensen.MorassTwo.suffixLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.atlasLaw :=
  Jensen.MorassTwo.atlasLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.atlasLaw) :=
  Jensen.MorassTwo.atlasLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.pathLaw :=
  Jensen.MorassTwo.pathLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.bothRows) :=
  Jensen.MorassTwo.bothRows_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.largeStatement) ↔
    Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.statement) :=
  Jensen.MorassTwo.large_in_L_derives_iff

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.columnLaw :=
  Jensen.MorassTwo.columnLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.boundedColumnLaw :=
  Jensen.MorassTwo.boundedColumnLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.boundedColumnLaw) :=
  Jensen.MorassTwo.boundedColumnLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.panelLaw :=
  Jensen.MorassTwo.panelLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.boundedPanelLaw :=
  Jensen.MorassTwo.boundedPanelLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.boundedPanelLaw) :=
  Jensen.MorassTwo.boundedPanelLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.markLaw :=
  Jensen.MorassTwo.markLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.markedCompletion) :=
  Jensen.MorassTwo.markedCompletion_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example (h : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.markedConstruction)) :
    Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.statement) :=
  Jensen.MorassTwo.marked_in_L_derives h

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.resetLaw :=
  Jensen.MorassTwo.resetLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.smallLiftLaw :=
  Jensen.MorassTwo.smallLiftLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.smallLiftLaw) :=
  Jensen.MorassTwo.smallLiftLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.requestLaw :=
  Jensen.MorassTwo.requestLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.matchStep) :=
  Jensen.MorassTwo.matchStep_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.routeLaw :=
  Jensen.MorassTwo.routeLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.routeLaw) :=
  Jensen.MorassTwo.routeLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.gapReflectionLaw :=
  Jensen.MorassTwo.gapReflectionLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.minimumLaw :=
  Jensen.MorassTwo.minimumLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.freeRouteLaw :=
  Jensen.MorassTwo.freeRouteLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.directSystemLaw :=
  Jensen.MorassTwo.directSystemLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.directConstruction) :=
  Jensen.MorassTwo.directConstruction_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.jumpLaw :=
  Jensen.MorassTwo.jumpLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.jumpLiftLaw :=
  Jensen.MorassTwo.jumpLiftLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.jumpRouteLaw) :=
  Jensen.MorassTwo.jumpRouteLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.concentrationLaw :=
  Jensen.MorassTwo.concentrationLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.rankLaw :=
  Jensen.MorassTwo.rankLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.rankCriterion) :=
  Jensen.MorassTwo.rankCriterion_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example (d : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.rankGoal)) :
    Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.statement) :=
  Jensen.MorassTwo.ranks_in_L_derives d

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.rankOrderLaw :=
  Jensen.MorassTwo.rankOrderLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.singleMarkLaw :=
  Jensen.MorassTwo.singleMarkLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.referenceLaw :=
  Jensen.MorassTwo.referenceLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.firstBoundary :=
  Jensen.MorassTwo.firstBoundary_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.initialRanks) :=
  Jensen.MorassTwo.initialRanks_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.localCriterion) :=
  Jensen.MorassTwo.localCriterion_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.capLiftLaw :=
  Jensen.MorassTwo.capLiftLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.endpointLaw :=
  Jensen.MorassTwo.endpointLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFL Jensen.MorassTwo.endpointConstruction :=
  Jensen.MorassTwo.endpointConstruction_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.endpointConstruction) :=
  Jensen.MorassTwo.endpointConstruction_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.closedRanks) :=
  Jensen.MorassTwo.closedRanks_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.finiteEntrances :=
  Jensen.MorassTwo.finiteEntrances_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.finiteEntrances) :=
  Jensen.MorassTwo.finiteEntrances_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.cutBlocks) :=
  Jensen.MorassTwo.cutBlocks_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.commonPanelsLaw :=
  Jensen.MorassTwo.commonPanelsLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.freeFrontLaw) :=
  Jensen.MorassTwo.freeFrontLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.frozenOrder :=
  Jensen.MorassTwo.frozenOrder_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.transportRows :=
  Jensen.MorassTwo.transportRows_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.transportBehavior :=
  Jensen.MorassTwo.transportBehavior_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.transportLift) :=
  Jensen.MorassTwo.transportLift_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.growingLaw :=
  Jensen.MorassTwo.growingLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.growingLaw) :=
  Jensen.MorassTwo.growingLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.allEntrances :=
  Jensen.MorassTwo.allEntrances_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.allEntrances) :=
  Jensen.MorassTwo.allEntrances_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.alternateLaw :=
  Jensen.MorassTwo.alternateLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.interpolationLaw :=
  Jensen.MorassTwo.interpolationLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.interpolationLaw) :=
  Jensen.MorassTwo.interpolationLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.amalgamLaw :=
  Jensen.MorassTwo.amalgamLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.roomLaw :=
  Jensen.MorassTwo.roomLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.roomLaw) :=
  Jensen.MorassTwo.roomLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.transportCriterion :=
  Jensen.MorassTwo.transportCriterion_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.guideLimit :=
  Jensen.MorassTwo.guideLimit_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.guideLimit) :=
  Jensen.MorassTwo.guideLimit_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.exposedLaw :=
  Jensen.MorassTwo.exposedLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.exposureTest :=
  Jensen.MorassTwo.exposureTest_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.exposureTest) :=
  Jensen.MorassTwo.exposureTest_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.foldLaw :=
  Jensen.MorassTwo.foldLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.foldLift :=
  Jensen.MorassTwo.foldLift_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.foldLift) :=
  Jensen.MorassTwo.foldLift_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.shiftLaw :=
  Jensen.MorassTwo.shiftLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.shiftLaw) :=
  Jensen.MorassTwo.shiftLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.changeLaw :=
  Jensen.MorassTwo.changeLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.changeLaw) :=
  Jensen.MorassTwo.changeLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.changeLimitLaw :=
  Jensen.MorassTwo.changeLimitLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.changeLimitLaw) :=
  Jensen.MorassTwo.changeLimitLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.siteLaw :=
  Jensen.MorassTwo.siteLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.siteLaw) :=
  Jensen.MorassTwo.siteLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.forestLaw :=
  Jensen.MorassTwo.forestLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.forestLaw) :=
  Jensen.MorassTwo.forestLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.crownLaw :=
  Jensen.MorassTwo.crownLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.crownLaw) :=
  Jensen.MorassTwo.crownLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.twinLaw :=
  Jensen.MorassTwo.twinLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.twinLaw) :=
  Jensen.MorassTwo.twinLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.twinShiftLaw :=
  Jensen.MorassTwo.twinShiftLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.twinShiftLaw) :=
  Jensen.MorassTwo.twinShiftLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.windowLaw :=
  Jensen.MorassTwo.windowLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.windowLaw) :=
  Jensen.MorassTwo.windowLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.twinLimitLaw :=
  Jensen.MorassTwo.twinLimitLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.twinLimitLaw) :=
  Jensen.MorassTwo.twinLimitLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.pairLaw :=
  Jensen.MorassTwo.pairLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.pairLaw) :=
  Jensen.MorassTwo.pairLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.pairTopLaw :=
  Jensen.MorassTwo.pairTopLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.pairTopLaw) :=
  Jensen.MorassTwo.pairTopLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.railLaw :=
  Jensen.MorassTwo.railLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.railLaw) :=
  Jensen.MorassTwo.railLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.horizontalLimitLaw :=
  Jensen.MorassTwo.horizontalLimitLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.horizontalLimitLaw) :=
  Jensen.MorassTwo.horizontalLimitLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.branchLaw :=
  Jensen.MorassTwo.branchLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.branchLaw) :=
  Jensen.MorassTwo.branchLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.towerBranchLaw :=
  Jensen.MorassTwo.towerBranchLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.towerBranchLaw) :=
  Jensen.MorassTwo.towerBranchLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.anchorLaw :=
  Jensen.MorassTwo.anchorLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.anchorLaw) :=
  Jensen.MorassTwo.anchorLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.universalLegLaw :=
  Jensen.MorassTwo.universalLegLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.universalLaw :=
  Jensen.MorassTwo.universalLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.universalLaw) :=
  Jensen.MorassTwo.universalLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.rowIntervalLaw :=
  Jensen.MorassTwo.rowIntervalLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.rowIntervalLaw) :=
  Jensen.MorassTwo.rowIntervalLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.intervalLiftLaw :=
  Jensen.MorassTwo.intervalLiftLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.intervalLiftLaw) :=
  Jensen.MorassTwo.intervalLiftLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.gapCofinalityLaw :=
  Jensen.MorassTwo.gapCofinalityLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.gapCofinalityLaw) :=
  Jensen.MorassTwo.gapCofinalityLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.lateGapLaw :=
  Jensen.MorassTwo.lateGapLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.lateGapLaw) :=
  Jensen.MorassTwo.lateGapLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.stemLaw :=
  Jensen.MorassTwo.stemLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.stemLaw) :=
  Jensen.MorassTwo.stemLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.clockLaw :=
  Jensen.MorassTwo.clockLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.clockLaw) :=
  Jensen.MorassTwo.clockLaw_in_L_derives

-- The ambient V = L hypothesis supplies diamond on this stationary domain.
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example (vl : V.{u}.SatisfiesSentence Axioms.vl_axiom) (reg : κ.IsRegular) :
    ∃ p C d, DiamondClubGuessing
      (CofinalityPoints (PCF.Point (Order.succ κ)) κ) κ p C d := by
  have ht := isRegular_succ reg.aleph0_le
  have hu := reg.aleph0_le.trans_lt (Order.lt_succ κ)
  have hs := cofinalityPoints_stationary reg ht (Order.lt_succ κ)
  exact (diamond_of_V_eq_L vl hu ht hs).club_guessing_at ht hu reg.aleph0_le Subset.rfl

-- 与根审计共用全名。上文的短名仍在原来的局部作用域中解析。
run_cmd Checks.printAxioms Checks.Names.morassTwoBridge
run_cmd Checks.printAxioms Checks.Names.principleBridge
run_cmd Checks.printAxioms Checks.Names.constructibleBridge
