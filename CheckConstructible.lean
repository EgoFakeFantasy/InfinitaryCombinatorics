import InfinitaryCombinatorics.Constructible
import InfinitaryCombinatorics.Principles.SpecialTree
import InfinitaryCombinatorics.PCF.Reflection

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

#print axioms InfinitaryCombinatorics.Constructible.Universe.successor_alternatives
#print axioms InfinitaryCombinatorics.Constructible.Universe.statement_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.statement_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.square_in_L
#print axioms InfinitaryCombinatorics.Constructible.Universe.drop_of_not_square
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

#print axioms InfinitaryCombinatorics.Jensen.Diamond.statement_derives
#print axioms InfinitaryCombinatorics.Jensen.Diamond.statement_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.DiamondPlus.statement_derives
#print axioms InfinitaryCombinatorics.Jensen.DiamondPlus.starStatement_derives
#print axioms InfinitaryCombinatorics.Jensen.DiamondPlus.statement_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.DiamondPlus.starStatement_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Universe.diamond_statement_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.diamond_statement_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.diamondPlus_statement_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.diamondPlus_statement_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.diamondStar_statement_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.diamondStar_statement_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.diamond_of_V_eq_L
#print axioms InfinitaryCombinatorics.Constructible.Universe.diamondPlus_of_V_eq_L
#print axioms InfinitaryCombinatorics.Constructible.Universe.diamondStar_of_V_eq_L
#print axioms InfinitaryCombinatorics.Constructible.Universe.square_with_diamondPlus_at_cardinal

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

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.fill_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.fill_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.reduction_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.reduction_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.bounded_in_L_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.bounded_in_L_derives_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Proper_d.fill
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Resets_d.short
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Panels.atlas
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.extension_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.finite_derives
#print axioms InfinitaryCombinatorics.MorassTwo.Atlas.criterion
#print axioms InfinitaryCombinatorics.Constructible.two_code_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.native_morass_two_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.complete_proper_in_L
#print axioms InfinitaryCombinatorics.Constructible.Universe.simplified_two_of_successors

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

#print axioms InfinitaryCombinatorics.Jensen.Morass.Diagram_d.light_on
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CutAction_d.product
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Insertion.pull
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Insertion.enumerate
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Insertion.tag_first
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Insertion.copy_inj
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CopyFork.split
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TailPlan.build
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TailTable.stage
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TailTable.embedding
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TailTable.right
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.right_extension
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.rightExtension_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.rightExtension_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stages_d.upper_successor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.upperSuccessor_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.upperSuccessor_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LowerCopy.stages
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.extend
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.towerStep_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.towerStep_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.start_tower
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.finite_towers
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.finiteTowers_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.finiteTowers_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.prescribed_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.tower_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.NativeTower.step
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.finite_tower
#print axioms InfinitaryCombinatorics.Constructible.Universe.finite_tower_in_L

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.continuous :=
  Jensen.MorassTwo.continuous_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.continuous) :=
  Jensen.MorassTwo.continuous_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Initial.grow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Initial.inclusions
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Prolong_d.post
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Inclusion_d.prolong
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Prolong_d.vertical
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Left_d.inclusion
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Lefts_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerStep_d.spans
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Space.selectEnd
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.factor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.joint
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Left_d.image_product
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.points
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.arrows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.transition
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.small_family
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.lights
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.lower_union
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.ends
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.close_at
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.close
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.continuous_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.continuous_in_L_derives
#print axioms InfinitaryCombinatorics.MorassTwo.Embedding.Prolongs.eq
#print axioms InfinitaryCombinatorics.MorassTwo.Stages.DirectAt.unique
#print axioms InfinitaryCombinatorics.Constructible.Drawing.code_eq_iff_fn_eq
#print axioms InfinitaryCombinatorics.Constructible.Drawing.Reads.prolong_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.spans_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.cofinal_rows_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.direct_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.openTower_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.continuous_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.NativeOpenTower.close
#print axioms InfinitaryCombinatorics.Constructible.Universe.continuous_in_L

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.longTowers :=
  Jensen.MorassTwo.longTowers_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.longTowers) :=
  Jensen.MorassTwo.longTowers_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerAt_d.prefix
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Keeps_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerStep_d.keeps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerChain.gather
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerUnion.stages
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerUnion.spans
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Spans_d.dominates
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CofinalRows_d.small
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerUnion.heights
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerUnion.full_height
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerUnion.proper_limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerChain.complete
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Preferred_d.request
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Preferred_d.cut
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.preferred
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Respects_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerChain.advance
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerRun.exists_run
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ProperTables_d.tower
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerAt_d.extend
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.long_towers
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.all_towers
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.longTowers_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.longTowers_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.entrance_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.direct_row_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.row_rule_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.proper_pair_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.long_tower_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.long_tower
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.LongTower.tower_at
#print axioms InfinitaryCombinatorics.Constructible.Universe.long_tower_in_L
#print axioms InfinitaryCombinatorics.Constructible.Universe.tower_in_L

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.levelProjection :=
  Jensen.MorassTwo.levelProjection_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.levelProjection) :=
  Jensen.MorassTwo.levelProjection_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.projectionLaw :=
  Jensen.MorassTwo.projectionLaw_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Embedding_d.level_map
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LevelMap_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LevelMap_d.product
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.project_table
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Projection.triangle
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Projection.directed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Projection.fork
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Projection.cover
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Projection.diagram
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stages_d.project
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.projectionLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.projectionLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.long_towers_initial
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.projected_towers
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.System_d.project
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.levelProjection_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.levelProjection_in_L_derives
#print axioms InfinitaryCombinatorics.MorassTwo.Stages.IsProjection.small
#print axioms InfinitaryCombinatorics.MorassTwo.Stages.IsProjection.family_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.rooted_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.projected
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.write_projection
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.projection_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.projected_tower_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.projected_tower_in_L

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.spansLaw :=
  Jensen.MorassTwo.spansLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.pivotLaw :=
  Jensen.MorassTwo.pivotLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.extendAll) :=
  Jensen.MorassTwo.extendAll_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Lefts_d.old
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Embedding_d.rigid_point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Embedding_d.rigid_image
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SpanLimit.first
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SpanLimit.old_levels
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SpanLimit.old_points
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SpanLimit.old
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Left_d.post_fixed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SpanLimit.lift_arrow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SpanLimit.lefts
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stages_d.spans
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stages_d.old_levels
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.spansLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.spansLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PointStep_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Amalgamation_d.point_step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.fixes_factors
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.point_steps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.first_move
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.unique_pivot
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.pivotLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.pivotLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.at_index
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.extend_all
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.extendAll_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.extendAll_in_L_derives
#print axioms InfinitaryCombinatorics.MorassTwo.Embedding.Pivot.left
#print axioms InfinitaryCombinatorics.MorassTwo.Embedding.Pivot.before
#print axioms InfinitaryCombinatorics.MorassTwo.Embedding.HasPivot.rigid
#print axioms InfinitaryCombinatorics.MorassTwo.Stages.Pivots.old_levels
#print axioms InfinitaryCombinatorics.Constructible.Drawing.Reads.fixes_through_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.Reads.pivot_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.Reads.unique_pivot_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.pivots_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.old_levels_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.all_left
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.tower_extension_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.extend_tower_in_L

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.spineLaw :=
  Jensen.MorassTwo.spineLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.spineLaw) :=
  Jensen.MorassTwo.spineLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitRow.earlier_pair
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.bounds
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.club
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.preimage
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.centre
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Centre_d.centred
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.centre_eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.triangle
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.factor_at
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.tail_factors
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.tail_points
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JumpAt_d.discontinuous
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.jump
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.spine
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Spine_d.no_eventually_direct
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerExtension_d.eventually_direct
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.not_direct
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.System_d.spine
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.spineLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.spineLaw_in_L_derives
#print axioms InfinitaryCombinatorics.MorassTwo.Stages.Spine.club
#print axioms InfinitaryCombinatorics.MorassTwo.Stages.Spine.not_continuous
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.diagonal
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.jump_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.read_centre
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.write_centre
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsSpine.mem
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.read_spine
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.write_spine
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.spine_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.spine
#print axioms InfinitaryCombinatorics.Constructible.Universe.spine_in_L

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.suffixLaw :=
  Jensen.MorassTwo.suffixLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.atlasLaw :=
  Jensen.MorassTwo.atlasLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.atlasLaw) :=
  Jensen.MorassTwo.atlasLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Left_d.suffix
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Suffix_d.refine_to
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Embedding_d.reflect_lt
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Through.pull_suffix
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Through.carry_point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Through.carry_arrow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Through.carry_suffix
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Through.join_suffix
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Amalgamation_d.step_cut
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Skips_d.missed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Pivot_d.above
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.StepCut_d.common
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Through.hit_suffix
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Through.missed_suffix
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Through.step_suffix
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.suffix_step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.suffixes
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.common_suffix
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.suffixLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.suffixLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Piece.includes_of_stages
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Embedding_d.reflect_eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.joint
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.two_over
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.transport
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LowerJoin_d.map
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Suffix_d.join
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.insert
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.directed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.factor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.reaches
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.point_lt
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.transfer
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.strict
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.arrow_order
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.adjacent
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.ordered
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.pair_cases
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.fixed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.fork
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.diagram
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.diagram_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.atlasLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.atlasLaw_in_L_derives
#print axioms InfinitaryCombinatorics.MorassTwo.Embedding.Suffix.refine_to
#print axioms InfinitaryCombinatorics.MorassTwo.Embedding.Suffix.pair
#print axioms InfinitaryCombinatorics.Constructible.Drawing.Reads.skips_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.Reads.read_suffix
#print axioms InfinitaryCombinatorics.Constructible.Drawing.Reads.write_suffix
#print axioms InfinitaryCombinatorics.Constructible.Drawing.Reads.common_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.suffixes_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.suffixes
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.proper_piece_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.atlas_drawing_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.atlas_drawing_in_L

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

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Through.same_last
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.coincide
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.small_contribution
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.widths
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LowerCopy.piece
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LowerCopy.atlas
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LowerCopy.proper
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.make
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.hit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.ray
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.common
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.inj
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ancestor_chain
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.large_chain
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TogetherFrom_d.cofinal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TogetherFrom_d.symm
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TogetherFrom_d.ray
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.compare_paths
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.automatic_chain
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LargeAtlas_d.source
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LargeAtlas_d.build
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LargeAtlas_d.chain
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LargeAtlas_d.append_lower
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.System_d.large_atlas
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ancestorLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ancestorLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.pathLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.pathLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.largeStatement_iff
#print axioms InfinitaryCombinatorics.MorassDiagram.Path.Ray.lt_of_le
#print axioms InfinitaryCombinatorics.MorassDiagram.Path.Below.asymm
#print axioms InfinitaryCombinatorics.Constructible.Drawing.read_path
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsPath.decode
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsPath.write
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsPath.eq_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsPath.below_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsPath.comparable
#print axioms InfinitaryCombinatorics.Constructible.Drawing.chain_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.rel_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LargeAtlas_d.complete
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.large_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.bothRows_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.bothRows_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.largeCriterion_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.largeCriterion_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.large_iff_statement
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.large_in_L_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.large_in_L_derives_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.large_atlas_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.large_atlas_in_L_iff

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.columnLaw :=
  Jensen.MorassTwo.columnLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.boundedColumnLaw :=
  Jensen.MorassTwo.boundedColumnLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.boundedColumnLaw) :=
  Jensen.MorassTwo.boundedColumnLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.coordinate
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.lift
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.agree
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.rise
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.rise_eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.rise_lt
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.trans
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.single
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.forwards
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Column_d.ext
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.column_set
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.column
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.pair
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.test
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.column_trans
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.bounded_omega
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnDescent.common
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnDescent.impossible
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.minimum
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnRank_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.enumerate
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnRank_d.covers
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnRank_d.strict
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnRank_d.same_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnRank_d.move
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.collapse
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.collapse_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.constant_rank
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.constant_values
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.projectionAt_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.path
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.constant
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.same_cell
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.assemble
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.rows_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.rows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.old
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.columnLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.columnLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.boundedColumnLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.boundedColumnLaw_in_L_derives
#print axioms InfinitaryCombinatorics.MorassTwo.Stages.VerticalRow.move
#print axioms InfinitaryCombinatorics.MorassTwo.Stages.VerticalRow.same_stage
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.projection_path
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.vertical_path
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.read_vertical
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsVertical.decode
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsVertical.write
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.vertical_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.columns_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.columns_in_L_iff

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.panelLaw :=
  Jensen.MorassTwo.panelLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.boundedPanelLaw :=
  Jensen.MorassTwo.boundedPanelLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.boundedPanelLaw) :=
  Jensen.MorassTwo.boundedPanelLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.continue_rect
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.send
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.send_eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.send_trans
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.cover
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.follow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.move_value
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.total
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.single
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.order
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.graph
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.graph_eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.natural
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.preserve
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.products_at
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.product
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.old_graph
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.generated_old
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.build_table
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.leg_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.rows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.copies
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.adjacent
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.branches_at
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.critical_later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.split_at
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.display
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.first_fixed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.split
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.critical
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.old_segment
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.old_stage
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.old_upper
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.over_map
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelCut.embedding
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.factor_above
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelCut.fits
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.pieces
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.piece_union
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.directed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.atlas
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.diagram
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.realize
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.same_rows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.induce_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.induce_bounded
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.induce_regular
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.panelLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.panelLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.boundedPanelLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.boundedPanelLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.read_panels
#print axioms InfinitaryCombinatorics.Constructible.Drawing.truncations_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.induced_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.induced_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.induced_in_L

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

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.read_mark
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.mark_value
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.mark_edge
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.marked_path
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.mark_unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.mark_cross
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.mark_injection
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.many
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.mark_index
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.key_at
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.stationary_key
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.large_key_fibre
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkIndex.support
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.supported
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.supports
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.shared
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.paths
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.stationary_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.many_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.openProjection_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.cofinal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AtTop.large
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AtTop.large_iff_stationary
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.markLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.markLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.markedConstruction_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AtTop.complete
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.markedCompletion_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.markedCompletion_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.of_marked
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.marked_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.mark_edge_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.supports_mark_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.mark_supports_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.many_marks_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.of_marks_in_L

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.resetLaw :=
  Jensen.MorassTwo.resetLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.smallLiftLaw :=
  Jensen.MorassTwo.smallLiftLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.smallLiftLaw) :=
  Jensen.MorassTwo.smallLiftLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.fixed_factor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.fixed_tail
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.factor_reset
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.reset_shift
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.raise_reset
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.higher_map
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.target_limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.repeats
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Vertical_d.replace_last
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Through.congruent
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Left_d.equal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stages_d.bounded_before
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Bounded_d.prolong
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Prolong_d.equal_to
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.narrow_target
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.ready
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.rooms
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.projected_terminal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.cut_tail
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.lift_terminal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.direct_row
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.successor_view
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.top_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.projects
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Terminal_d.replace
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.realizes
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.projected_end
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.over
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.small_image
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.small_rank
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.narrow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.narrow_union
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.key
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.same_key
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SmallAtlas.few_at
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SmallAtlas.few_over
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SmallAtlas.few_via
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SmallAtlas.few
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PickAction_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.pick_action
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ProjectedEnd_d.trim
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrimEnd_d.realizes
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrimEnd_d.light
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.small
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrimEnd_d.reduced
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrimEnd_d.sub
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrimEnd_d.lift
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrimEnd_d.tower
#print axioms InfinitaryCombinatorics.Constructible.Drawing.assemble_table
#print axioms InfinitaryCombinatorics.Constructible.Drawing.end_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.extend_top
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.reset_end
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.reset_lift
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.reset_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.reset_bounded
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.resetLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.resetLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.boundedResetLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.boundedResetLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.end_at_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.reset_lift_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.reset_lift_in_L
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.trim
#print axioms InfinitaryCombinatorics.Constructible.Drawing.trim_projection
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrimEnd_d.projects
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.small_end
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SmallStart_d.end_over
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SmallStart_d.lift_of_induced
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SmallStart_d.lift_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SmallStart_d.lift_bounded
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SmallLift_d.step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.smallLiftLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.smallLiftLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.reduced_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.small_lift_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.small_lift_in_L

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

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift.no_drop
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift.value
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift.sub
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Right_d.shift
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.from_predecessor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.split_index
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SplitIndex_d.branches
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Left_d.level_graph
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwoBranches.match_step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.graph_product_unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Matches.triangle
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Projects_d.before_append
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Matches.append
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerStep_d.matches
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MatchedTower_d.advance
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.matchStep_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.matchStep_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SplitPlan_d.split
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Follows_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SeenThrough_d.at_succ
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.seen_zero
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.seen_next
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Aligned.projects
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Aligned.follows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Aligned.successor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Aligned.keep_limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Aligned.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Aligned.recursion
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Aligned.finish
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.old_min
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.failure
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.BlockedRoute_d.discontinuous
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Aligned.problem
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Aligned.resume
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.request_plan
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RequestPlan_d.eligible
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.requestLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.requestLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.route
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.route_continuous
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.routeLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.routeLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.follows_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.routed_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.NativeTower.match_step
#print axioms InfinitaryCombinatorics.Constructible.Universe.routed_in_L
#print axioms InfinitaryCombinatorics.Constructible.Universe.routed_requests_in_L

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

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ArrowGap_d.transfer
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ArrowGap_d.not_fixed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ArrowGap_d.lift_first
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ArrowGap_d.lift_last
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ArrowGap_d.factors
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift.gap_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ArrowGap_d.adjacent
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ArrowGap_d.earlier
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.source
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.target
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.old
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.image
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.factors
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.lift_point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.point_inj
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.pull
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.adjacent
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.preserve_smaller
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.reflect_adjacent
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.reflect_first
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.reflect_last
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.restrict_interval
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.tail_interval
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.reflect_step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.reflect
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.reflect_tail
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.gapReflectionLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.gapReflectionLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.at_fixed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.below_fixed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.crossing
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.right
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Through.split_leg
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Through.reflective
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Reflective_d.congr
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GoodEntrance_d.reflective
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitRow.catch_two
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.read_point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.point_lt
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.pull_gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.limit_reflection
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.reflect_step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.reflective
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.upperGapLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.upperGapLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.read_interval
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.read_missing
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.read_across
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.final_cut
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FinalCut.site
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FinalCut.floor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FinalCut.le
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FinalCut.upward
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FinalCut.moves
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FinalCut.label
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FinalCut.interval
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FinalCut.drop
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FinalCut.first_drop
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FirstDrop.before
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FirstDrop.missing
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FirstDrop.successor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FirstDrop.not_fixed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FirstDrop.read_right
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FirstDrop.read_step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FinalCut.reads_above
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FinalCut.reading
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FinalCut.descend
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FinalCut.below_bad
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.bad_positive
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.good_min
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.minimumLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.minimumLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.zero_plan
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ZeroPlan_d.eligible
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ZeroPlan_d.good
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ZeroPlan_d.unblocked
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.index_le_width
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.DirectLower_d.width
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AtTop.panel_bounds
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AtTop.upper
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AtTop.direct
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Routed_d.projection
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Routed_d.top
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.proper_part
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.directConstruction_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.free_route
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.freeRouteLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.freeRouteLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.direct_systems
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.directSystemLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.directSystemLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.direct_construction
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.directConstruction_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.directConstruction_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.Reads.fixedEntrance_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.goodEntrance_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.goodEntrances_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.freeRoute_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.fixed_limit_in_L
#print axioms InfinitaryCombinatorics.Constructible.Universe.free_route_in_L
#print axioms InfinitaryCombinatorics.Constructible.projectedOnCode_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.direct_system_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.direct_presentation_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.direct_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.direct_in_L
#print axioms InfinitaryCombinatorics.MorassTwo.Stages.FixedEntrances.at_right
#print axioms InfinitaryCombinatorics.MorassTwo.Stages.fixedEntrances_iff

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.jumpLaw :=
  Jensen.MorassTwo.jumpLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.jumpLiftLaw :=
  Jensen.MorassTwo.jumpLiftLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.jumpRouteLaw) :=
  Jensen.MorassTwo.jumpRouteLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FirstDrop.read_above_split
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FinalCut.descend_later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ReadsCut_d.split
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ReadsCut_d.product
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ReadsCut_d.raise
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.read_tail
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.read_at_split
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.at_entrance
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.through_entrance
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.fixed_source
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Right_d.congr
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transition_d.branch
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.read_crossing
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.read_successor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapRecord_d.support
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapRecord_d.site
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.middle
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointCut.frame
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointCut.carry
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointCut.frame_label
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointCut.hit_floor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Quiet.one
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ReadingStart.ix
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ReadingStart.through_next
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ReadingStart.answer
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ReadingStart.through_limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ReadingStart.through
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Quiet.above
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Quiet.lower_read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Quiet.read_bad
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Quiet.lower_bad
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FirstDrop.split_gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Quiet.read_after
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Quiet.bad_below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointCut.cofinal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnMin_d.jumps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AllMin_d.jumps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointCut.selection
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FinalCut.after_drop
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointCut.last_record
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointCut.bad_test
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.jump_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.jumps_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.jumpLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.jumpLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SmallStart_d.jump_lift_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.BlockedRoute_d.failed_test
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.jump_route
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.jumpLiftLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.jumpLiftLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.jumpRouteLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.jumpRouteLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.RecordedJump.internal
#print axioms InfinitaryCombinatorics.Constructible.RecordedJump.ranked
#print axioms InfinitaryCombinatorics.Constructible.WellFoundedJumps.internal
#print axioms InfinitaryCombinatorics.Constructible.Universe.wellFoundedJumps_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.induced_iff_wellFoundedJumps_in_L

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

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.large_fibre
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalListing.same_rank
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalListing.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnRank_d.listing
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.proper_stage
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.prefix_image
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.rect_of_ray
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SameRects_d.symm
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SameRects_d.edge
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SameRects_d.paths
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SameRects_d.ray
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SameRects_d.below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PathMismatch_d.symm
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedTop.symm
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedTop.ord
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedTop.path
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedTop.earlier
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedTop.coincide
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedTop.at_point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedTop.edge
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedTop.ordered
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedTop.rect
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AtTop.early_label
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AtTop.early_level
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AtTop.next_edge
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedSteps.symm
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedSteps.top
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedSteps.point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedSteps.rise
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedSteps.meet
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedSteps.column
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedSteps.rank
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedSteps.rows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.point_edge
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedSteps.same_columns
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedSteps.lift_point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedSteps.lift_edge
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedSteps.lift_path
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedSteps.path_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.incidence_code
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.tags
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tags.slot
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tags.decode
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tags.fact
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tags.rectangle
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tags.edge
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tags.action
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tags.match_steps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PossiblePath_d.code
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PathAtCode_d.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AtTop.atlas_for_paths
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tags.realize
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Simultaneous_d.each
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.concentrate
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.small_power_of_constructible
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.concentrationLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.concentration_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.concentration_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.full_line
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.path_book
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PathBook_d.listing
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PathBook_d.numbered
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PathBook_d.position
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.path
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.down
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.compare_across
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PathBook_d.transfer
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SharedSteps.position
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Reachable_d.down
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.unbounded_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Reachable_d.code
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ReachAtCode_d.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PathBook_d.contains
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tags.collect_ranks
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UnboundedRanks_d.collect
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Simultaneous_d.ranks
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ranks_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.rankGoal_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.rank_conclusion
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.rankLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.rankCriterion_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.rankCriterion_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.of_unbounded_ranks
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ranks_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsPath.hasPosition
#print axioms InfinitaryCombinatorics.Constructible.Universe.path_position_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.individualRank_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.individualRanks_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.individualRanks_iff_joint
#print axioms InfinitaryCombinatorics.Constructible.Universe.of_individualRanks
#print axioms InfinitaryCombinatorics.Constructible.Universe.rankGoal_in_L_iff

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

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.compare_traces
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankPoint_d.last
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankPoint_d.bound
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankPoint_d.rank
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankPoint_d.get
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankPoint_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankPoint_d.strict
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankPoint_d.later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankPoint_d.earlier
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.rank_seen
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankComparison.step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankComparison.club
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankPoint_d.injective
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankComparison.embed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankComparison.point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankComparison.values
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClubLE_d.often
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.ordinal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.compare
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.club_le
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.le_of_often
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.often_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.club_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.club_eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.position
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.reference_levels
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.reference_rank
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.reference_in_L
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnRank_d.below_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankedLimit.tall_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelLimit.stationary_one
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.restrict_stationary
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.path_value_ord
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Reachable_d.test
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LocalTest_d.reach
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.localTest_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.referenceTest_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.referenceTests_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.equal_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.rankOrderLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.singleMarkLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.referenceLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.localGoal_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Copies_d.same_rects
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SameRects_d.position
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.initial_path
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.only
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.stable
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.initial_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.climb_along
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.climbs_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.climbing_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AtTop.initial
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.firstBoundary_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.initialRanks_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.initialRanks_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.initialRanks_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.localSuccess_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.localCriterion_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.localCriterion_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.local_rank_goals
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.local_rank_in_L_derives_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.local_goal_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Universe.columnChain_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.tallColumn_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.meetsPath_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.individualRank_iff_mark
#print axioms InfinitaryCombinatorics.Constructible.Universe.initial_individualRank
#print axioms InfinitaryCombinatorics.Constructible.Universe.first_individualRank_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.localGoal_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.often_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.club_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.compare_positions_in_L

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

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.few_pairs
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.tip
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tip_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tip_d.hit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tip_d.fix
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tip_d.value
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tip_d.input
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tip_d.output
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tip_d.lift_lt
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tip_d.arrow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tip_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.tip_cell
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipCell_d.eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.tip_table
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipRows.cell
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipRows.row
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipRows.leg
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipRows.pick
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipRows.triangle
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipRows.fork
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipRows.cover
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipRows.factor_above
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipRows.join
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipRows.diagram
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipRows.stage
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipRows.low
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipRows.label
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipRows.arrow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TipRows.critical
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.full_cap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapValue_d.top
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapValue_d.proper
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Cap_d.get
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Cap_d.input
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Cap_d.output
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Cap_d.bound
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Cap_d.value
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Cap_d.strict
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Cap_d.mono
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Cap_d.reflect
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Cap_d.reflect_le
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Cap_d.under
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Space.cap_code
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.cap_graph_ext
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapCode_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapCode_d.picture
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapImage_d.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Cap_d.send
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapCode_d.capped
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.oa
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.ob
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.full
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.last
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.endpoint
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.point_below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.functions
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.order
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.commute
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.natural
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.horizontal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.embedding
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapValue_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Cap_d.product
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.level_map
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.equal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.vertical
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.vertical_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.cap_cell
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapCell_d.eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.cap_table
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.cap_rows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.old
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.cell
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.leg
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.put
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.put_full
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.projection
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.maps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.light
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.lights
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.cap_fixed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Cap_d.fixed_bound
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift.start
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift.last
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift.preimage
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift.initial_value
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.fixed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.first
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.left
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.left_leg
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Capped.right
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SeesCap.pull
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Cap_d.pull
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.cap_refine
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapLimit.oc
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapLimit.seen
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapLimit.adjoin
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapLimit.adjoin_two
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.pull
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.join
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.three
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.cover_levels
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.cover_points
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.cover_arrows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.factor_last
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.earlier
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.triangles
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.stages
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.upper_bound
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.as_projection
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapPanel.advance_point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapPanel.lift_smaller
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapPanel.read_smaller
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapPanel.literal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapPanel.endpoint
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapPanel.read_map
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapPanel.labels
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapPanel.width
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapPanel.narrow_rows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapPanel.endpoints
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Position_d.same_path_rank
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.endpoint_reference
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapPanel.endpoint_path
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapPanel.spectrum
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CapRows.lifted
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.endpoint_diagram
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.endpoint_system
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointDiagram_d.reachable
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.capLiftLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.endpoints
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.endpointLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.endpointConstruction_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.closedRanks_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.endpointConstruction_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.endpointConstruction_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.closedRanks_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.closedRanks_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsPath.identity_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.endpoint_rows_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.coded_position_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.endpoint_spectrum_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.endpoint_drawing_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.endpoint_system_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.endpoint_presentation_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.endpoint_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.endpoint_in_L
#print axioms InfinitaryCombinatorics.Constructible.Universe.closedRanks_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.closed_individualRank
#print axioms InfinitaryCombinatorics.Constructible.Universe.first_individualRank
#print axioms InfinitaryCombinatorics.Constructible.Universe.climbing_mark_in_L

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.finiteEntrances :=
  Jensen.MorassTwo.finiteEntrances_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.finiteEntrances) :=
  Jensen.MorassTwo.finiteEntrances_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.cutBlocks) :=
  Jensen.MorassTwo.cutBlocks_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift.first_value
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift.push
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift.straight_push
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.bottom
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.bottom_label
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.bottom_critical
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.bottom_map
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RightExtension_d.pivot_at
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Critical_d.fork_choice
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerStep_d.fork_choice
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.pad_move
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PaddedMove_d.tower
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PaddedMove_d.keeps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PaddedMove_d.later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PaddedMove_d.match_reset
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Pivot_d.carries
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Vertical_d.after_fixed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transition_d.common_entrance
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerStep_d.install
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LowerCopy.fork_choice
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ForkChoice_d.push_at
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.InRun_d.elim_self
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ChosenCut_d.step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.BeforeCuts_d.step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CutEffect_d.initial
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CutEffect_d.next
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Reset_d.zero_split
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RigidRun_d.earlier
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PaddedMove_d.extend_run
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Postfactor_d.more
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Postfactor_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fired_d.more
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fired_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PaddedMove_d.fired
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Replays_d.next
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CutRun_d.start
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CutRun_d.append
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.HasRun_d.step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.run
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerStep_d.match_block
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CutRun_d.close
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.block
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.write_pick
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CutCalendar_d.insert
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.cut_calendar
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CutEffect_d.exact_gaps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.cut_set
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.later_cut_set
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.finite_entrance
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.finiteEntrances_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.finiteEntrances_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.cutBlocks_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.cutBlocks_in_L_derives
#print axioms InfinitaryCombinatorics.MorassTwo.Embedding.Pivot.incoming
#print axioms InfinitaryCombinatorics.MorassTwo.Embedding.Pivot.prepend
#print axioms InfinitaryCombinatorics.Constructible.Drawing.arrow_gap_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.exact_cuts_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.ReadsFamily.installed_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.cut_witness_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.NativeTower.finite_entrance

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.commonPanelsLaw :=
  Jensen.MorassTwo.commonPanelsLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.freeFrontLaw) :=
  Jensen.MorassTwo.freeFrontLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.BottomMove_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerStep_d.bottom_move
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PaddedMove_d.bottom_move
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Projection.reset_at
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Projection.resets_at
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Projection.bottom_of_reset
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.bottom_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Projects_d.copy_view
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.ordinary
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.pull_below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.reset_bound
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.old_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.same_old
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.same_limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.same_view
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.common_panels
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CommonPanels_d.start
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CommonPanels_d.align
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.commonPanelsLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.commonPanelsLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CommonPanels_d.finish
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CommonPanels_d.complete
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.free_front
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.freeFrontLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.freeFrontLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.front_iff
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.NativeOpenTower.free_front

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

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.transport_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.high
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.follow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.carried
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rider_d.later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rider_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rider_d.ray
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rider_d.lower
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rider_d.pull
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rider_d.up_to
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Carried_d.compare
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rider_d.under
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rider_d.frozen
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rider_d.captures
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.segment
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.minimum
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Carried_d.path
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.carriers_ex
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.line
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.small
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.frozenOrder_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.frozenOrder_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rider_d.shadow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.room_at_marks
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.record_gate
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.transport_registry
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TransportRow.record
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TransportRow.rank
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TransportRow.arrows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.realize
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.transportRows_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.transportRows_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TransportEnd_d.completed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.last
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.marked
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.earlier_map
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.fixed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.freezes
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.through_point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.gap_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.straight
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.incoming_gaps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.behavior
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.transportBehavior_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.transportBehavior_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CommonPanels_d.transport
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.transportLift_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.transportLift_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.later_gap_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.terminal_gaps_iff

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.growingLaw :=
  Jensen.MorassTwo.growingLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.growingLaw) :=
  Jensen.MorassTwo.growingLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.next_gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Within_d.pending
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.NextGap_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Gains_d.back
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Gains_d.strict
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Gains_d.then_gain
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Pushed_d.within
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.growingMap_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GrowingMap.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GrowingMap.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GrowingMap.freezes
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GrowingMap.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GrowingMap.product
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwoLevels_d.pass
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Right_d.space_after
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.width_point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.bounded_before_row
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.shift_above_width
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Pushed_d.gains
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.shift_tail_growing
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PaddedMove_d.growing
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.grow_gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ComparisonRow_d.eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.comparison_table
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.progressChain_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ProgressChain.comparisons
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Comparisons.mark
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Comparisons.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Comparisons.comparison
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Comparisons.transport
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Comparisons.freeze
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Comparisons.row_bounds
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Assembled.at_row
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Assembled.factor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Assembled.product
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Assembled.common
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Assembled.union_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Assembled.within
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Assembled.final_bound
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Assembled.final_comparison
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ProgressChain.limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CommonPanels_d.growing
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.growingLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.growingLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.gap_union_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.growing_union

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.allEntrances :=
  Jensen.MorassTwo.allEntrances_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.allEntrances) :=
  Jensen.MorassTwo.allEntrances_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.install_cuts
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.track_code
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackCode_d.eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackAt_d.eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackAt_d.restrict
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EntranceRun.rule
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EntranceRun.start
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EntranceRun.previous
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EntranceRun.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.track_choice
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EntranceRun.towers
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EntranceRun.distinct
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EntranceRun.active_bound
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EntranceRun.impossible
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EntranceRun.gather
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.lim
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.low
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.stages
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.spans
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.cof
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.cell
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EntranceRun.rows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.index_le
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.upper_cell
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.labels
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.compare
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Through_d.rooted
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.high
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.chain
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.moves
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.through
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.advance
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EntranceRun.successor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EntranceRun.initial
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackExtension.continue_run
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.finish_of_limits
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TrackLimit.close
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.finish_track
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.prescribe
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.arbitrary_cut_set
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.all_entrances
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.allEntrances_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.allEntrances_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.NativeCutWitness.extend_all
#print axioms InfinitaryCombinatorics.Constructible.Coordinates.NativeTower.all_entrances

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.alternateLaw :=
  Jensen.MorassTwo.alternateLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.interpolationLaw :=
  Jensen.MorassTwo.interpolationLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.interpolationLaw) :=
  Jensen.MorassTwo.interpolationLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Alternate_d.post
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ArrowGap_d.opposite
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.alternative_step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.alternatives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.alternate_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.alternateLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.alternateLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stretch.reserve
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stretch.act
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stretch.ov
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stretch.ow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stretch.fill_mem
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stretch.insert_mem
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stretch.insert
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stretch.insert_eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stretch.lower
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stretch.upper
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stretch.below_filler
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stretch.insert_lt
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stretch.insert_order
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stretch.interpolate
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.tail_space
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.row_dominates_index
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.wide_row
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.prefix_gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stretch.restrict
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.order_fill
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Interpolates_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Interpolates_d.exact_cuts
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.install_interpolation
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.represented_cuts
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.interpolate
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.interpolated_entrance
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.interpolationLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.interpolationLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.order_gaps
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.same_gaps
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.factor_with_gaps
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.interpolate_on_branch

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.amalgamLaw :=
  Jensen.MorassTwo.amalgamLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.roomLaw :=
  Jensen.MorassTwo.roomLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.roomLaw) :=
  Jensen.MorassTwo.roomLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapRoom_d.separate
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapRoom_d.missing
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.copy_in_room
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.widen_gaps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RoomValue_d.mem
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SlotValue_d.room
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Roomy_d.slot
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SlotValue_d.minimal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SlotValue_d.eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SlotValue_d.strict
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkSpan.bound
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkSpan.mono
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkSpan.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkSpan.gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkSpan.before
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkSpan.cut
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkSpan.available
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Placing.pick
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Placing.value_mem
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Placing.single
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Placing.upper
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Placing.increasing
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Placing.order
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Placing.place
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkSpan.required
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkSpan.clean_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PlacedMarks_d.common
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkSpan.placed_unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkSpan.intersection
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ReadyChart_d.marking
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkSpan.source
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.chart_pool
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ChartAnswer_d.key
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ChartAnswer_d.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ChartAnswer_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ChartKey_d.answer
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Roomy_d.table
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkTable_d.get
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkTable_d.shared
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Roomy_d.all_marks
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.amalgamLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.amalgamLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.room_pivot
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.past_endpoint
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RowRoom_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RowRoom_d.marks
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.install_room
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CarriesAt_d.factors
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CommonBranch_d.arrows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.shared_wide_row
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.roomy_entrance
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.common_branch
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.roomLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.roomLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.fits_marks
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.marking
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.cut_anchor
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.below_mark_cut
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.clean_marks
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.only_marks
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.answers
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.common_marked_branch

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.transportCriterion :=
  Jensen.MorassTwo.transportCriterion_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.guideLimit :=
  Jensen.MorassTwo.guideLimit_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.guideLimit) :=
  Jensen.MorassTwo.guideLimit_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.line_of_minimum
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.realize_of_minimum
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapRider_d.carried
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CarrierMin_d.gaps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.path_antisymm
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.floor_at
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.smaller
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LeastRider_d.gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.gap_below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.gap_minimum
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.gap_minimum_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TransportEnd_d.minimum
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.completion_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapRider_d.rank
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrderGuide_d.later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rider_d.strict_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrderGuide_d.compare
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrderGuide_d.minimum
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.rank_guide
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankGuide_d.guide
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.guide_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrderGuide_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.lift_mark
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.common_marks
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.image_order
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.image_unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.pullback
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CompletedTransport.mark_front
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.transportCriterion_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.transportCriterion_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TransportEnd_d.marked
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.marked_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GuideFront_d.full
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.guideLimit_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.guideLimit_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.full_guide

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.exposedLaw :=
  Jensen.MorassTwo.exposedLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.exposureTest :=
  Jensen.MorassTwo.exposureTest_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.exposureTest) :=
  Jensen.MorassTwo.exposureTest_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ArrowGap_d.crossing
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Right_d.level_gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapRecord_d.terminal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapRecord_d.interval
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.exposed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.exposed_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Exposed_d.approached
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Approached_d.only
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.sparse_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.terminal_cover
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.guide_cover
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.single_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.exposedLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.exposedLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SmallStart_d.single_lift_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.exposureTest_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.exposureTest_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.gap_limit_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.exposed_iff

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.foldLaw :=
  Jensen.MorassTwo.foldLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.foldLift :=
  Jensen.MorassTwo.foldLift_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.foldLift) :=
  Jensen.MorassTwo.foldLift_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.line
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.sub
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.mark
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.pair
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.follow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LinkedColumn_d.carried
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.from_column
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.from_path
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.common
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.comparison
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.same_column
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.same_path
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.path_minimum
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.column_minimum
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.minimum_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.guide_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.index
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.index_eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FoldLimit.chain
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FoldLimit.nt
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FoldLimit.earlier_level
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FoldLimit.higher_row
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FoldLimit.smaller
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FoldLimit.fixed_old
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FoldLimit.late_pair
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FoldLimit.late_graph
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FoldLimit.old_value
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Fold.index_numbered
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FoldLimit.number
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IndexedFold.column_rank
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IndexedFold.label_read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IndexedFold.to_gate
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IndexedFold.panel_of_view
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IndexedFold.from_gate
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IndexedFold.entries
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IndexedFold.append
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IndexedFold.registry
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.linked
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SmallLift_d.linked
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.foldLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.foldLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SmallStart_d.fold_lift_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.foldLift_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.foldLift_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.reads_columns_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.linked

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.shiftLaw :=
  Jensen.MorassTwo.shiftLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.shiftLaw) :=
  Jensen.MorassTwo.shiftLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleGap_d.no_drop
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleGap_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleGap_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MovesOne_d.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MovesOne_d.product
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleMotion_d.transport
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.selected_row
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.selected_legs
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.motion_table
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleMotion_d.step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleMotion_d.guide
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tall_d.no_fixed_past_reset
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Transport.bounds_of_later_fixed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleMotion_d.bounds
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleMotion_d.below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleMotion_d.terminal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleMotion_d.finish
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleMotion_d.complete
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftLeg_d.pivot
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift_d.motion
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleMotion_d.shift
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.shift_front
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftArrow_d.leg
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.shift_table
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Climb_d.source
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftArrow_d.rise
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftArrow_d.product
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift_d.row_transport
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift_d.fold
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.shift_test
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.shiftLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.shiftLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.shifts_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.terminal_shift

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

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift.single
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleGap_d.after_fixed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.right_shift
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftLeg_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftLeg_d.at_rows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftLeg_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftLeg_d.action
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftAction_d.dest
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftAction_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftAction_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftAction_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftAction_d.product
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift_d.acts
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftAction_d.register
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitArrows_d.shift_action
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftFront_d.last
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftTest_d.action
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.cut_image
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AllMarks_d.change
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkChange_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Roomy_d.bounded
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RangeBound_d.after
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RowMark_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Change_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Change_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.reset_next
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.right_action
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CommonBranch_d.change
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkCone_d.site
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkCone_d.eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkCone_d.shift
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkLine.mark
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkLine.site
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkLine.data
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkLine.step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkLine.later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkLine.bounds
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkLine.labels
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkLine.guide
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkLine.pullback
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkLine.used
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkLine.higher_label
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkLine.earlier_gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkLine.end_bound
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkLine.end_gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkLine.end_change
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftTest_d.line
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftTest_d.marks
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftTest_d.close_marks
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.change
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.changeLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.changeLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.change_limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.changeLimitLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.changeLimitLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.mark_change
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.change_iff

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.siteLaw :=
  Jensen.MorassTwo.siteLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.siteLaw) :=
  Jensen.MorassTwo.siteLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalPlan_d.rows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalPlan_d.small
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalPlan_d.leg
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalPlan_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalPlan_d.arrow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalPlan_d.product
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalPlan_d.covers
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.site_code
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteAt_d.eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteAt_d.index
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteAt_d.restrict
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteAt_d.extend
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteSequence_d.run
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.state
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.tower
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.link
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.same_time
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.strict
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteState_d.label
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteLink_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ChangeBridge_d.next
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.clock
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteClock.inside
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteClock.ord
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteClock.limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteClock.small
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteClock.dominates
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteClock.full
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FirstSite_d.mono
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FirstSite_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.first
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteClock.ceiling
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteFill_d.eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteFill_d.tower
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteFill_d.keeps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteClock.fill
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteClock.towers
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteClock.gather
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteClock.short
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteClock.finish
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteUnion.keeps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteUnion.root
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteUnion.moves
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteUnion.point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteUnion.below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteUnion.increasing
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteUnion.order
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteUnion.higher
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteUnion.index
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteUnion.mark
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteUnion.change
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteUnion.preserve
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteIndex.hit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteIndex.climb
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteIndex.shift
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteLeg_d.eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteIndex.leg
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteIndex.graph
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteIndex.cone
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteIndex.close
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteSequence_d.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.site_choice
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.complete
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalPlan_d.realize
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.siteLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.siteLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsPlan.cell
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsPlan.represents
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsPlan.plan
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ordinalPlan_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsPlan.placed
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsPlan.realize

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.forestLaw :=
  Jensen.MorassTwo.forestLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.forestLaw) :=
  Jensen.MorassTwo.forestLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.record
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteLeg_d.eqOnForest
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IncomingSites.leg
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IncomingSites.graph
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IncomingSites.cone
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IncomingSites.close
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ForestPlan_d.rows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ForestPlan_d.small
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ForestPlan_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ForestPlan_d.arrow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ForestPlan_d.factor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ForestPlan_d.parent
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ForestPlan_d.often
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ForestPlan_d.covers
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalPlan_d.forest
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteIndex.incoming
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IncomingSites.hit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteIndex.next_incoming
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteIndex.prune
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleGap_d.shorten
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftLeg_d.wait
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftAction_d.wait
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Change_d.wait
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.before
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.old_mark
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LastParent_d.convey
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ChangeBridge_d.fork
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.endpoints
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.through
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.forest
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.rooted_mark
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ForestPlan_d.initial
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ForestPlan_d.realize
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ForestPlan_d.build
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.forestLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.forestLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsForest.cell
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsForest.represents
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsForest.plan
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.forestPlan_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsForest.placed
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsForest.realize
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.place_at

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.crownLaw :=
  Jensen.MorassTwo.crownLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.crownLaw) :=
  Jensen.MorassTwo.crownLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankSlice_d.make
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankSlice_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankSlice_d.sub
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankSlice_d.narrow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankSlice_d.all
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceArrow_d.make
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceArrow_d.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceArrow_d.arrow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceArrow_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceArrow_d.product
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceMaps_d.make
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceMaps_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceTable.make
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceTable.maps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceTable.leg
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceTable.covers
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceTable.plan
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceTable.below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceTable.terminal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.terminal_plan
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.light_above
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerAt_d.above
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ProperTables_d.openAbove
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.above
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteIndex.above
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TerminalPlan_d.small
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Crown_d.mark
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkAtKappa_d.width
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkAtKappa_d.small
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteTable_d.index
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Crown_d.change
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Crown_d.rule
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Crown_d.record
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TerminalPlan_d.finish
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TerminalPlan_d.build
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.mark_at_kappa_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.crownLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.crownLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.criticalMark_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.critical_spectrum
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsCone.cell
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsCone.represents
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.read_cone
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsCone.plan
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.terminalPlan_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsCone.compare
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsCone.realize
#print axioms InfinitaryCombinatorics.Constructible.Universe.critical_mark_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.critical_cone_in_L_iff

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.twinLaw :=
  Jensen.MorassTwo.twinLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.twinLaw) :=
  Jensen.MorassTwo.twinLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.arrow_product
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkChange_d.pull
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkChange_d.transport
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TransportedChange_d.exact_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Embedding_d.point_graph
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PointGraph_d.arrow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PointGraph_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ShiftAction_d.witness
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleWitness_d.action
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleWitness_d.at_rows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleWitness_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleGap_d.gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleGap_d.double
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleWitness_d.join
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PointGraph_d.push
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleWitness_d.later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RangeBound_d.precompose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinLeg_d.second
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ChangeBridge_d.carry
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinStart_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinStart_d.finish
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinChange_d.first
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinChange_d.level
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ChangeBridge_d.twin
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.twin
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.twinLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.twinLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.transported_change
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.TransportedComparison.exact_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.jointComparison_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.joint_extension
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.mark_pullback

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.twinShiftLaw :=
  Jensen.MorassTwo.twinShiftLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.twinShiftLaw) :=
  Jensen.MorassTwo.twinShiftLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.no_drop_at_gaps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RisingTrack.below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RisingTrack.terminal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleMotion_d.rising
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.tagged_graph
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RisingTrack.bounds
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.reset_view
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.marked_view
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Shift_d.pivots
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PivotRun_d.row_transport
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PivotRun_d.fold
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TagStep_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TagBasis_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.tag_table
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TagBasis_d.transport
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TagBasis_d.guide
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.tag_pair
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinGap_d.tagged
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinMotion_d.points
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinMotion_d.basis
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinMotion_d.select
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinTrack.lower
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinTrack.higher
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinTrack.terminal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinTrack.finish
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinMotion_d.complete
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinChange_d.link
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinShift_d.motion
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinMotion_d.shift
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinShift_d.pivots
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.twin_front
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Approached_d.pair
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.twin_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.twin_test
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.twinShiftLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.twinShiftLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.shiftsTwo_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.terminal_two

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.windowLaw :=
  Jensen.MorassTwo.windowLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.windowLaw) :=
  Jensen.MorassTwo.windowLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.twin_targets
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.right_restrict
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CommonBranch_d.change_last
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkSite_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnLabels_d.bound
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnLabels_d.order
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnLabels_d.least
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointCut.marked_floor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointCut.no_labelled_descent
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.high_min
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.twin_min
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.nondecreasing
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.between
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Along.stable
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapRecord_d.moves
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapRecord_d.outside
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapRecord_d.at_last
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ActiveSplit_d.previous
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ActiveSplit_d.record
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ActiveSplit_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LastPivot_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ActiveSplit_d.restrict
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LastPivot_d.critical
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LastPivot_d.support
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleWitness_d.locked
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinWindow_d.lower
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinWindow_d.higher
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinChange_d.arcs
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.VerticalMarks_d.data
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.VerticalMarks_d.codes
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.VerticalMarks_d.code
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.VerticalMarks_d.carry
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.VerticalMarks_d.pull
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.VerticalMarks_d.guide
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinEnd_d.rect
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinWindows_d.lower
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinWindows_d.higher
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinMarked_d.minimum
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LastPivot_d.match_action
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinStart_d.window
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.change_last
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.twin_window
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.window_lift
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.windowLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.windowLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.vertical_arc_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.window_extension

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.twinLimitLaw :=
  Jensen.MorassTwo.twinLimitLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.twinLimitLaw) :=
  Jensen.MorassTwo.twinLimitLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinArc_d.actions
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinArc_d.link
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinChange_d.arc
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnLabels_d.rank_order
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnLabels_d.rank_eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnLabels_d.make_mark
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.VerticalMarks_d.covers
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.VerticalMarks_d.reflect_rank
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.VerticalMarks_d.limit_mark
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.terminal_point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.terminal_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.row_mark
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PanelRow.terminal_pullback
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinFront_d.terminal_arc
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinFront_d.close
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinFront_d.finish
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.twin_limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.twinLimitLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.twinLimitLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.carries_mark_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.twin_arc_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.closed_pair

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.pairLaw :=
  Jensen.MorassTwo.pairLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.pairLaw) :=
  Jensen.MorassTwo.pairLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteLeg_d.eqOnSchedule
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteRun.build_graph
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteIndex.plan_graph
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkPullback_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CarriesMark_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinGap_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinArc_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CarriesMark_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinArc_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinWindow_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.pair_code
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteCode_d.eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairCode_d.eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairAt_d.eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairAt_d.index
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairState_d.second
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairSequence_d.run
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairRun.state
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairRun.link
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairRun.same_time
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairLink_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinBridge_d.next_pair
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairSequence_d.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.pair_choice
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairRun.tracks
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairTracks.lower
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairTracks.upper
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.width_profile
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteState_d.profile
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairRun.schedule
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairSchedule.firstRun
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairSchedule.secondRun
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairUnion.sndUnion
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairUnion.keeps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairUnion.record
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairUnion.window
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairUnion.index
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairIndex.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairIndex.hit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairIndex.shift
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteIndex.vertical_cone
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairIndex.cones
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SiteClock.interval
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairIndex.windows
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairIndex.marked
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairIndex.close_limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairRun.record
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairSchedule.full
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairRun.tables
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.rooted_pair
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalPlan_d.initial_pair
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalPlan_d.realize_pair
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalPlan_d.build_pair
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.pairLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.pairLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsPlan.place_pair
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsPlan.realize_pair

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.pairTopLaw :=
  Jensen.MorassTwo.pairTopLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.pairTopLaw) :=
  Jensen.MorassTwo.pairTopLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairRun.above
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairIndex.above
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairTable_d.index
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairCap_d.top
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairCap_d.arc
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairTop_d.small
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TerminalPlan_d.finish_pair
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TerminalPlan_d.build_pair
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.pair_top_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.pairTopLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.pairTopLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.criticalPair_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.critical_pair_spectrum
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsCone.realize_pair
#print axioms InfinitaryCombinatorics.Constructible.Universe.critical_pair_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.critical_cones_in_L_iff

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

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Embedding_d.point_inj
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Embedding_d.pull_point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PointGraph_d.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PointGraph_d.eq_of_first
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Embedding_d.natural_square
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Embedding_d.image_inj
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinLink_d.rail
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rail_d.src
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rail_d.bounds
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rail_d.target
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rail_d.source_eq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rail_d.through
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rail_d.carry
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rung_d.image
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rung_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rung_d.injective
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rung_d.pullback
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rung_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.rung_origin
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rung_d.factor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rung_d.at_later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinGap_d.first_moves
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinArc_d.square
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RungCone.origin
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RungCone.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RungCone.next
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RungCone.history
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RungTail_d.index
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RungTail_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RungCone.book
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairRun.rungs
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairCap_d.rungs
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairTable_d.rungs
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.railLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.railLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TerminalPlan_d.horizontal_limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.horizontalLimitLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.horizontalLimitLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.horizontal_square
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.reads_horizontal_limit
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsCone.horizontal_limit
#print axioms InfinitaryCombinatorics.Constructible.Universe.horizontal_limit_in_L_iff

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

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.DifferAt_d.first
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FirstDifference_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FirstDifference_d.gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.differ_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.before
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.fixed_hit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.right_differences
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TracksDifference_d.congr
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.branch_successor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Through.difference_hit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Through.tracks_difference
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.branch_limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.branch_step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.tracks
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.first_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.first_preimage
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Alternate_d.first_difference
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapFrame.push_gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.branch_action
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rail_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rung_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.BranchAction_d.restrict
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TowerAt_d.branch_action
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.branchLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.branchLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.towerBranchLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.towerBranchLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.differs
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.first_diff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.first_entry
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.branch_image
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsBranches.internal
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.branches_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.tower_branches_in_L_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.tower_branches_in_L

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.anchorLaw :=
  Jensen.MorassTwo.anchorLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.anchorLaw) :=
  Jensen.MorassTwo.anchorLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinBridge_d.next_mark
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkPullback_d.paste
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.mark_triangle_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorLeg_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorLeg_d.advance
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorLeg_d.carry
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorLeg_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorState_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorState_d.place
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorSites_d.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.anchor_choice
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkedSquare_d.product_at
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RowMark_d.along
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorEnd.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorEnd.leg
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorEnd.compare
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorEnd.product
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorEnd.all_gaps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorEnd.at_limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SingleWitness_d.post
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinStart_d.horizontal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinStart_d.opens
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkedSquare_d.remark
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinBridge_d.anchor_step
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorSites_d.limit_gaps
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairCap_d.anchor_path
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchoredDiagram_d.top
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.twin_window_stages
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairRun.limit_rule
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.open_every_input
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalPlan_d.anchor_start
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairRun.anchor_next
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalPlan_d.anchor_run
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TerminalPlan_d.anchor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.anchor_top_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.anchorLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.anchorLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.mark_gaps
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.anchor_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.anchor_spectrum
#print axioms InfinitaryCombinatorics.Constructible.Universe.anchor_in_L_iff

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.universalLegLaw :=
  Jensen.MorassTwo.universalLegLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.universalLaw :=
  Jensen.MorassTwo.universalLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.universalLaw) :=
  Jensen.MorassTwo.universalLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RankSlice_d.pull_rank
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceRestriction_d.make
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceRestriction_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceRestriction_d.square
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceRestriction_d.last
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceViewEntry_d.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceViewEntry_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SliceTable.view
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.full_plan
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ArrowGap_d.first_slot
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FirstSlot_d.missed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkGaps_d.slots
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.switch_mark
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SwitchMark_d.between
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.BetweenMarks_d.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.BetweenMarks_d.arrow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SwitchMark_d.pullback
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkPullback_d.recover
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.GapSlots_d.realize
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkGaps_d.every
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Display_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Display_d.reflect
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.universalLegLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UniversalRow_d.view
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorTop_d.universal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.universal_row_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.universalLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.universalLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.switched
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.display_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.gap_slot
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.first_slot
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.fills_gaps
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.common_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.common_row_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.universal_row_in_L_iff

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

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.transfer_read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.across_unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.column_ancestor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointAt_d.below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.across_order
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.minimum_across
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnLabels_d.clear
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnLabels_d.first_interval
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IntervalVisit_d.pairs
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IntervalVisit_d.least
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IntervalCoverage_d.minimum
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.IntervalSource_d.below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ColumnLabels_d.endpoint
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CoveredEnds_d.coverage
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ChargedLeg_d.source
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkChange_d.charge
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.source_of_dense_marks
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.CoveredEnds_d.high
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointCut.late_below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointCut.first_end
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.interval_min
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.BoundedRecords_d.high_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TailJumps_d.intervals
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.all_intervals
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.from_intervals
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.rowIntervalLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.rowIntervalLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SmallStart_d.interval_lift
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.intervalLiftLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.intervalLiftLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Drawing.joint_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.interval_source_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.visit_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.interval_rows_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.interval_induction_in_L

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

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TwinStart_d.opens_after
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairCap_d.anchor_path_leg
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rail_d.before_split
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FreshGaps_d.copy
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LateStep_d.of_predecessor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LateStep_d.of_limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LateStep_d.of_zero
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LateSites_d.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.late_choice
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Rung_d.before_rails
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.before_rails
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SplitRail_d.above
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TailFactor_d.transport
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SplitImage_d.gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LateFactor_d.restrict
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FreshGaps_d.late
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorEnd.fresh_across
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorEnd.late_after
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorEnd.clock_limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorEnd.recurrence
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.gap_from_later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LateFactor_d.gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.RecurringLeg_d.permanent
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointAt_d.later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.joint_bound_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PermanentGap_d.cut
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointCut_d.le
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointCut_d.mono
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointCut_d.missed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PermanentGap_d.above
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PermanentGap_d.limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PermanentGap_d.cuts
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PermanentGap_d.cofinality
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorEnd.right_gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorEnd.right_cofinality
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PermanentGap_d.profile
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.gapCofinalityLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.gapCofinalityLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.AnchorEnd.long_marks
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LateDiagram_d.top
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.PairRun.anchor_next_late
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.OrdinalPlan_d.anchor_run_late
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.cof_eq_of_sequence
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.cof_eq_of_internal
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TerminalPlan_d.anchor_late
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.late_top_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.lateGapLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.lateGapLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.skipped_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Anchor.skipped_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.LateAnchor.long_marks
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.LateAnchor.cofinalities
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.late_anchor_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.late_anchor_spectrum
#print axioms InfinitaryCombinatorics.Constructible.Universe.late_anchor_in_L_iff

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

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.leg_product_right
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.leg_product_left
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.leg_factor_above
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointAt_d.read_below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointCut_d.eventually
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointCut_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Timing.point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Timing.cut
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Timing.request
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.short_time_bound
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Timing.piece
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.InPlan_d.index
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.InPlan_d.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.InPlan_d.later
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FirstPlan_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.FirstPlan_d.no_limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TerminalPlan_d.first_label
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Timing.join_after
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.clock_limit_point
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockRun.fn
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockRun.high
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockRun.inc
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockRun.advance
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockRun.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Timing.clock_run
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.arrow_of_rise
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockRun.arrow
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockRun.clock
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Timing.clock
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.BirthCut_d.le
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.BirthCut_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Timing.activate
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointAt_d.by_level
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.BirthCut_d.visible
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.BirthCut_d.original
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Timing.timed_fn
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.BirthCut_d.after
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Timing.timed
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ExactImage_d.lift
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TimedMark_d.exact_image
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stem_d.last
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stem_d.le
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stem_d.exists_at
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stem_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TailFactor_d.stem
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stem_d.pull
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stem_d.factor
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.StemLeg_d.compose
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.StemLeg_d.split
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stem_d.absorb
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Stem_d.common
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.stem_family
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.stemLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.stemLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.StemLeg_d.hits
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkPullback_d.same_row
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TimedMark_d.lift
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockDiagram.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockDiagram.row
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockDiagram.book
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockDiagram.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.MarkPullback_d.cancel
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockDiagram.link
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SlotClock_d.below
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SlotClock_d.unbounded
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SlotClock_d.coverage
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockDiagram.squares
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Timing.realize
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LateTop_d.timing
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LateTop_d.family
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.clock_tower_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.clockLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.clockLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.level_sequence
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsClock.row
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.LateAnchor.read_clock
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsClock.faces_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsClock.book
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.LateAnchor.plan_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.clock_tower_read
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.clock_spectrum
#print axioms InfinitaryCombinatorics.Constructible.Universe.clock_tower_in_L_iff

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF Jensen.MorassTwo.cutFrontLaw :=
  Jensen.MorassTwo.cutFrontLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.cutFrontLaw) :=
  Jensen.MorassTwo.cutFrontLaw_in_L_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZFC Jensen.MorassTwo.clockCutLaw :=
  Jensen.MorassTwo.clockCutLaw_derives

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project in
example : Derives ZF (Jensen.Thinning.inL Jensen.MorassTwo.clockCutLaw) :=
  Jensen.MorassTwo.clockCutLaw_in_L_derives

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.joint_bound_image
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointCut_d.pull
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointCut_d.visible_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointCut_d.opens
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointAt_d.earlier
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointCut_d.continuous
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointCut_d.rises
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.seen_bound_iff
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.permanent_iff_bounds
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.cutFrontLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.cutFrontLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.InPlan_d.before_limit
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SlotClock_d.seen
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SlotClock_d.cut_at
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SlotClock_d.cofinal_bounds
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SlotClock_d.permanent
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SlotClock_d.section_seq
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SlotClock_d.section_cf
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointCut_d.between
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.JointCut_d.trace
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.SlotClock_d.traces
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointList_d.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.endpoint_list
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointList_d.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.EndpointList_d.between
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockEndpoints.read
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockEndpoints.unique
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockEndpoints.row
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockEndpoints.table
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockEndpoints.long_marks
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.ClockEndpoints.profiles
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LateTop_d.refine_clock
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.clock_cut_spectrum
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.clockCutLaw_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.clockCutLaw_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.endpoint_square
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.Represents.limit_marks
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsClock.endpoints
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsClock.endpoint_faces
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsClock.endpoint_table
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsClock.reflected
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ReadsClock.profiles_iff
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.ClockTower.paired
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.PairedClocks.tower
#print axioms InfinitaryCombinatorics.Constructible.Ordinals.paired_spectrum
#print axioms InfinitaryCombinatorics.Constructible.Universe.paired_clocks_in_L_iff

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TraceComparison.club
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.TraceComparison.width_gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.System_d.width_gap
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.System_d.no_copies
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.widthSeparation_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.widthSeparation_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Copies_d.no_upper
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.Copies_d.no_level_pieces
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.blocked_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.blocked_in_L_derives
#print axioms InfinitaryCombinatorics.Constructible.Universe.blocked_pair
#print axioms InfinitaryCombinatorics.MorassTwo.Stages.Simplified.width_gap_club
#print axioms InfinitaryCombinatorics.MorassTwo.Stages.Simplified.reflect_width
#print axioms InfinitaryCombinatorics.MorassTwo.Stages.Simplified.no_companion

#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.prepare_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.prepare_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.levelTest_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.levelTest_in_L_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.LevelPieces_d.finish
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.level_criterion
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.levelCompletion_derives
#print axioms InfinitaryCombinatorics.Jensen.MorassTwo.levelCompletion_in_L_derives
#print axioms InfinitaryCombinatorics.MorassTwo.markers_separate
#print axioms InfinitaryCombinatorics.Constructible.Drawing.marking_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.resets_iff
#print axioms InfinitaryCombinatorics.Constructible.Drawing.short_iff
#print axioms InfinitaryCombinatorics.Constructible.Chart.prepared_iff
#print axioms InfinitaryCombinatorics.Constructible.prepared_code_iff
#print axioms InfinitaryCombinatorics.Constructible.Universe.prepared_in_L
#print axioms InfinitaryCombinatorics.Constructible.Universe.prepared_pair
#print axioms InfinitaryCombinatorics.Constructible.Universe.marked_of_successors
