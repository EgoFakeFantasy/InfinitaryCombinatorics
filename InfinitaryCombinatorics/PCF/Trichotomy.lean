/- Adapted from EgoFakeFantasy/PCFAlephOmega4 (1425aaf), Apache-2.0.
   Local imports and extracts; see docs/PCF.md. -/
import InfinitaryCombinatorics.PCF.Exact

/-! Localization and the directedness trichotomy for indexed products. -/
namespace InfinitaryCombinatorics.PCF
open PcfProject
universe u
variable {I : Type u}

@[simp] theorem mk_length_level (θ : Cardinal.{u}) :
    Cardinal.mk (length θ).Level = θ := Cardinal.mk_ord_toType θ

def ExactPrinciple (a : I → Cardinal.{u}) (J : Ideal I) (θ : Cardinal.{u}) :=
  ∀ d : Point θ → Section a,
    (∀ {α β}, α < β → (frame a J).eventuallyPointwiseLt (d α) (d β)) →
    ∃ f, Exact J d f

theorem Exact.decomposition
    {A : I → Cardinal.{u}}
    {J : Ideal I}
    {θ : Cardinal.{u}}
    {d : Point θ -> ProductElement (frame A J)}
    {f : ClosedSection A}
    (i0 : Point θ)
    (hExact : Exact J d f) :
    (exists p : ProductElement (frame A J),
        (frame A J).IsPointwiseStrictUpperBound d p) \/
      (frame A J).IsCofinalFamily d \/
      exists X : I -> Prop,
        (J.localize X).IsProper /\
        (J.localize (fun k => Not (X k))).IsProper /\
        (exists p : ProductElement (frame A J),
          (frame A (J.localize X)).IsPointwiseStrictUpperBound d p) /\
        (frame A (J.localize (fun k => Not (X k)))).IsCofinalFamily d := by
  classical
  let X : I → Prop := fun i => f i ≠ ⊤
  let p : Section A := fun i => if h : f i ≠ ⊤ then (f i).untop h else d i0 i
  have hUpperOnX : ∀ α, (frame A (J.localize X)).eventuallyPointwiseLt (d α) p := by
    intro α
    refine J.subset_small (hExact.1 α) fun i hi hgood => hi.1 ?_
    have he : (p i : WithTop (Point (A i))) = f i := by
      have e : p i = (f i).untop hi.2 := dif_pos hi.2
      exact (congrArg (fun x : Point (A i) => (x : WithTop (Point (A i)))) e).trans
        (WithTop.coe_untop _ _)
    have hlt : (show Point (A i) from d α i) < p i := by
      apply WithTop.coe_lt_coe.mp
      rw [he]
      exact hgood
    exact ⟨hlt.le, hlt.not_ge⟩
  have hCofinalOffX : (frame A (J.localize fun i => ¬ X i)).IsCofinalFamily d := by
    intro h
    let g : Section A := fun i => if X i then d i0 i else h i
    have hg : Below J g f := by
      refine J.eventually_mono (hExact.1 i0) fun i hi => ?_
      by_cases hx : X i
      · have e : g i = d i0 i := if_pos hx
        rw [e]
        exact hi
      · have he : f i = ⊤ := not_not.mp hx
        rw [he]
        exact WithTop.coe_lt_top _
    obtain ⟨α, hα⟩ := hExact.2 g hg
    refine ⟨α, J.subset_small hα fun i hi hle => hi.1 ?_⟩
    have e : g i = h i := if_neg hi.2
    change g i ≤ d α i at hle
    rw [e] at hle
    exact hle
  by_cases hXSmall : J.Small X
  · right
    left
    intro h
    obtain ⟨i, hi⟩ := hCofinalOffX h
    refine ⟨i, J.subset_small (J.union_small hi hXSmall) ?_⟩
    intro k hk
    by_cases hkX : X k
    · exact Or.inr hkX
    · exact Or.inl ⟨hk, hkX⟩
  · by_cases hOffSmall : J.Small (fun k => Not (X k))
    · left
      refine ⟨p, ?_⟩
      intro i
      exact J.subset_small (J.union_small (hUpperOnX i) hOffSmall) (by
        intro k hk
        by_cases hkX : X k
        · exact Or.inl ⟨hk, hkX⟩
        · exact Or.inr hkX)
    · right
      right
      exact ⟨X, (J.localize_isProper_iff X).mpr hXSmall,
        (J.localize_isProper_iff (fun k => Not (X k))).mpr hOffSmall,
        ⟨p, hUpperOnX⟩, hCofinalOffX⟩
def DirectedAt
    (A : I → Cardinal.{u})
    (J : Ideal I)
    (theta : Cardinal.{u}) : Prop :=
  forall d : (length theta).Level ->
      ProductElement (frame A J),
    exists p : ProductElement (frame A J),
      (frame A J).IsPointwiseStrictUpperBound d p

/-! Bounding canonical `theta`-families upgrades directedness below `theta`
to directedness below the cardinal successor.  An arbitrary family of size
at most `theta` embeds into the canonical index type and is padded by one of
its members; the empty case is already covered by directedness below
`theta`. -/
theorem pointwiseStrictDirectedBelow_succ_of_directedAt
    {A : I → Cardinal.{u}}
    {J : Ideal I}
    {theta : Cardinal.{u}}
    (hThetaPos : 0 < theta)
    (hBelow : (frame A J).PointwiseStrictDirectedBelow theta)
    (hAt : DirectedAt A J theta) :
    (frame A J).PointwiseStrictDirectedBelow
      (Order.succ theta) := by
  classical
  intro iota hSmall d
  have hLe : Cardinal.mk iota <= theta :=
    Order.lt_succ_iff.mp hSmall
  by_cases hIota : Nonempty iota
  · let i0 : iota := Classical.choice hIota
    have hEmbedding :
        Nonempty (iota ↪ (length theta).Level) := by
      apply Cardinal.lift_mk_le.{0}.mp
      simpa using hLe
    let e : iota ↪ (length theta).Level :=
      Classical.choice hEmbedding
    let dCanonical : (length theta).Level ->
        ProductElement (frame A J) := fun alpha =>
      if h : alpha ∈ Set.range e then d (Classical.choose h) else d i0
    obtain ⟨p, hp⟩ := hAt dCanonical
    refine ⟨p, ?_⟩
    intro i
    have hEq : dCanonical (e i) = d i := by
      dsimp only [dCanonical]
      rw [dif_pos ⟨i, rfl⟩]
      congr 1
      apply e.injective
      exact Classical.choose_spec
        (⟨i, rfl⟩ : e i ∈ Set.range e)
    simpa only [hEq] using hp (e i)
  · have hZero : Cardinal.mk iota = 0 :=
      Cardinal.mk_eq_zero_iff.mpr (not_nonempty_iff.mp hIota)
    have hEmptySmall : Cardinal.mk iota < theta := by
      rw [hZero]
      exact hThetaPos
    exact hBelow iota hEmptySmall d

/-! A regular-length family can be recursively dominated by a
pointwise-strict increasing sequence whenever the product is strictly
directed below that length.  Cofinality of the original family is not used. -/
theorem pointwiseStrictDominatingSequence_of_directedBelow
    {A : I → Cardinal.{u}}
    {J : Ideal I}
    {theta : Cardinal.{u}}
    (hThetaRegular : Cardinal.IsRegular theta)
    (hDirected : (frame A J).PointwiseStrictDirectedBelow
      theta)
    (d : (length theta).Level ->
      ProductElement (frame A J)) :
    Nonempty (PointwiseStrictDominatingSequence
      (frame A J) (length theta) d) := by
  classical
  let L := length theta
  let F := frame A J
  letI : LinearOrder L.Level := by
    change LinearOrder theta.ord.ToType
    infer_instance
  letI : WellFoundedLT L.Level := inferInstanceAs (WellFoundedLT theta.ord.ToType)
  have hStep : forall (alpha : L.Level)
      (previous : forall beta, beta < alpha -> ProductElement F),
      exists q : ProductElement F,
        F.eventuallyPointwiseLt (d alpha) q /\
        forall beta hbeta,
          F.eventuallyPointwiseLt (previous beta hbeta) q := by
    intro alpha previous
    let predFamily : {beta : L.Level // beta < alpha} ->
        ProductElement F := fun beta => previous beta.1 beta.2
    have hPredSmall : Cardinal.mk {beta : L.Level // beta < alpha} <
        theta := by
      have hOrderType :
          (Cardinal.mk L.Level).ord =
            Ordinal.type (fun x y : L.Level => x < y) := by
        rw [show Cardinal.mk L.Level = theta by
          exact mk_length_level theta]
        exact (Ordinal.type_toType theta.ord).symm
      calc
        Cardinal.mk {beta : L.Level // beta < alpha} <
            Cardinal.mk L.Level := Cardinal.mk_Iio_lt alpha hOrderType
        _ = theta := mk_length_level theta
    obtain ⟨p, hp⟩ := hDirected _ hPredSmall predFamily
    let pair : ULift.{u} (Fin 2) -> ProductElement F := fun i =>
      if i.down = 0 then d alpha else p
    have hTwoSmall : Cardinal.mk (ULift.{u} (Fin 2)) < theta := by
      calc
        Cardinal.mk (ULift.{u} (Fin 2)) = 2 := by simp
        _ < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
        _ <= theta := hThetaRegular.aleph0_le
    obtain ⟨q, hq⟩ := hDirected (ULift.{u} (Fin 2)) hTwoSmall pair
    have hDq : F.eventuallyPointwiseLt (d alpha) q := by
      simpa only [pair, if_pos] using hq (ULift.up (0 : Fin 2))
    have hPq : F.eventuallyPointwiseLt p q := by
      have hOneNe : (1 : Fin 2) ≠ 0 := by decide
      simpa only [pair, if_neg hOneNe] using hq (ULift.up (1 : Fin 2))
    refine ⟨q, hDq, ?_⟩
    intro beta hbeta
    exact F.eventuallyPointwiseLt_trans
      (hp ⟨beta, hbeta⟩) hPq
  let seq : L.Level -> ProductElement F :=
    WellFounded.fix L.isWellOrder.wf
      (fun alpha previous => Classical.choose (hStep alpha previous))
  have hSeqEq : forall alpha,
      seq alpha = Classical.choose
        (hStep alpha (fun beta hbeta => seq beta)) := by
    intro alpha
    exact WellFounded.fix_eq _ _ alpha
  refine ⟨{
    seq := seq
    increasing := ?_
    dominates := ?_ }⟩
  · intro alpha beta hlt
    rw [hSeqEq beta]
    exact (Classical.choose_spec
      (hStep beta (fun gamma hgamma => seq gamma))).2 alpha hlt
  · intro alpha
    rw [hSeqEq alpha]
    exact (Classical.choose_spec
      (hStep alpha (fun beta hbeta => seq beta))).1

/-! Corollary 24.12 core.  Starting from an unbounded family of regular
length, strict directedness recursively produces an increasing sequence
which is still unbounded.  Lemma 24.10 supplies its closed exact upper bound,
and the top decomposition above forces either a global scale or a scale on a
positive localization. -/
theorem pointwiseStrictScale_or_localizedScale_of_unboundedFamily
    {A : I → Cardinal.{u}}
    {J : Ideal I}
    {theta : Cardinal.{u}}
    (hThetaRegular : Cardinal.IsRegular theta)
    (hDirected : (frame A J).PointwiseStrictDirectedBelow
      theta)
    (hExact : ExactPrinciple A J theta)
    (d : (length theta).Level ->
      ProductElement (frame A J))
    (hUnbounded : Not (exists p : ProductElement
        (frame A J),
      (frame A J).IsPointwiseStrictUpperBound d p)) :
    Nonempty (PointwiseStrictScale
      (frame A J) (length theta)) \/
      exists X : I -> Prop,
        (J.localize X).IsProper /\
        Nonempty (PointwiseStrictScale
          (frame A (J.localize X))
          (length theta)) := by
  obtain ⟨s⟩ := pointwiseStrictDominatingSequence_of_directedBelow
    hThetaRegular hDirected d
  obtain ⟨f, hf⟩ := hExact s.seq s.increasing
  let alpha0 : (length theta).Level :=
    Ordinal.ToType.mk ⟨0, hThetaRegular.ord_pos⟩
  rcases Exact.decomposition
      alpha0 hf with hBound | hCofinal | hSplit
  · exfalso
    apply hUnbounded
    obtain ⟨p, hp⟩ := hBound
    refine ⟨p, ?_⟩
    intro alpha
    exact (frame A J).eventuallyPointwiseLt_trans
      (s.dominates alpha) (hp alpha)
  · left
    exact ⟨{
      seq := s.seq
      increasing := s.increasing
      cofinal := hCofinal }⟩
  · obtain ⟨X, hXProper, hOffProper, _hBoundOnX, hCofinalOffX⟩ :=
      hSplit
    right
    refine ⟨fun k => Not (X k), hOffProper, ⟨{
      seq := s.seq
      increasing := ?_
      cofinal := hCofinalOffX }⟩⟩
    intro alpha beta hab
    exact (frame A J).eventuallyPointwiseLt_withLargerIdeal
      (J.localize (fun k => Not (X k)))
      (J.le_localize (fun k => Not (X k)))
      (s.increasing hab)

/-! Canonical Corollary 24.12 trichotomy: exact upper bounds and strict
directedness below a regular `theta` imply strict directedness at `theta`, a
global `theta`-scale, or a `theta`-scale on a positive localization. -/
theorem pointwiseStrictDirectedAt_or_scale_or_localizedScale
    {A : I → Cardinal.{u}}
    {J : Ideal I}
    {theta : Cardinal.{u}}
    (hThetaRegular : Cardinal.IsRegular theta)
    (hDirected : (frame A J).PointwiseStrictDirectedBelow
      theta)
    (hExact : ExactPrinciple A J theta) :
    DirectedAt A J theta \/
      Nonempty (PointwiseStrictScale
        (frame A J) (length theta)) \/
      exists X : I -> Prop,
        (J.localize X).IsProper /\
        Nonempty (PointwiseStrictScale
          (frame A (J.localize X))
          (length theta)) := by
  classical
  by_cases hAt : DirectedAt A J theta
  · exact Or.inl hAt
  · right
    simp only [DirectedAt, not_forall] at hAt
    obtain ⟨d, hd⟩ := hAt
    exact pointwiseStrictScale_or_localizedScale_of_unboundedFamily
      hThetaRegular hDirected hExact d hd

/-! Successor-directed form of the canonical trichotomy.  This is the
cardinal-successor conclusion appearing in Corollary 24.12; the other two
branches exhibit a global or positive-localized scale. -/
theorem pointwiseStrictDirectedBelow_succ_or_scale_or_localizedScale
    {A : I → Cardinal.{u}}
    {J : Ideal I}
    {theta : Cardinal.{u}}
    (hThetaRegular : Cardinal.IsRegular theta)
    (hDirected : (frame A J).PointwiseStrictDirectedBelow
      theta)
    (hExact : ExactPrinciple A J theta) :
    (frame A J).PointwiseStrictDirectedBelow
        (Order.succ theta) \/
      Nonempty (PointwiseStrictScale
        (frame A J) (length theta)) \/
      exists X : I -> Prop,
        (J.localize X).IsProper /\
        Nonempty (PointwiseStrictScale
          (frame A (J.localize X))
          (length theta)) := by
  rcases pointwiseStrictDirectedAt_or_scale_or_localizedScale
      hThetaRegular hDirected hExact with hAt | hScale | hLocalized
  · exact Or.inl (pointwiseStrictDirectedBelow_succ_of_directedAt
      hThetaRegular.pos hDirected hAt)
  · exact Or.inr (Or.inl hScale)
  · exact Or.inr (Or.inr hLocalized)

/-! A target-size family absorbs the scales on every positive localization
when each member of each such scale is eventually below some member of the
family. Under the cardinal bound in Corollary 24.12, the family is obtained
by enumerating all positive predicates and their scales. -/
def LocalizedScaleAbsorbingFamily
    (A : I → Cardinal.{u})
    (J : Ideal I)
    (theta : Cardinal.{u})
    (d : (length theta).Level ->
      ProductElement (frame A J)) : Prop :=
  forall X : I -> Prop, (J.localize X).IsProper ->
    forall s : PointwiseStrictScale
      (frame A (J.localize X)) (length theta),
    forall alpha, exists beta,
      (frame A (J.localize X)).eventuallyLe
        (s.seq alpha) (d beta)

/-! The supports on which a positive localization carries a scale.  Only the
predicate is retained in the subtype; properness and scale existence are
propositions, so one chosen scale per predicate suffices for the enumeration
argument in Corollary 24.12. -/
def LocalizedScaleSupport
    (A : I → Cardinal.{u})
    (J : Ideal I)
    (theta : Cardinal.{u}) :=
  {X : I -> Prop //
    (J.localize X).IsProper /\
      Nonempty (PointwiseStrictScale
        (frame A (J.localize X))
        (length theta))}

noncomputable def LocalizedScaleSupport.chosenScale
    {A : I → Cardinal.{u}}
    {J : Ideal I}
    {theta : Cardinal.{u}}
    (z : LocalizedScaleSupport A J theta) :
    PointwiseStrictScale
      (frame A (J.localize z.1))
      (length theta) :=
  Classical.choice z.2.2

/-! An injection enumerating every scale support and every position on its
chosen scale gives the absorbing family required in Corollary 24.12.  Values
outside the range are padded by an arbitrary product member. -/
theorem exists_localizedScaleAbsorbingFamily_of_supportEmbedding
    {A : I → Cardinal.{u}}
    {J : Ideal I}
    {theta : Cardinal.{u}}
    (d0 : ProductElement (frame A J))
    (e : LocalizedScaleSupport A J theta ×
        (length theta).Level ↪
      (length theta).Level) :
    exists d : (length theta).Level ->
        ProductElement (frame A J),
      LocalizedScaleAbsorbingFamily A J theta d := by
  classical
  let raw : LocalizedScaleSupport A J theta ×
        (length theta).Level ->
      ProductElement (frame A J) := fun z =>
    z.1.chosenScale.seq z.2
  let d : (length theta).Level ->
      ProductElement (frame A J) := fun beta =>
    if h : beta ∈ Set.range e then raw (Classical.choose h) else d0
  refine ⟨d, ?_⟩
  intro X hXProper s alpha
  let z : LocalizedScaleSupport A J theta :=
    ⟨X, hXProper, ⟨s⟩⟩
  obtain ⟨beta, hbeta⟩ := z.chosenScale.cofinal (s.seq alpha)
  refine ⟨e (z, beta), ?_⟩
  have hd : d (e (z, beta)) = z.chosenScale.seq beta := by
    dsimp only [d]
    rw [dif_pos ⟨(z, beta), rfl⟩]
    have hPair : Classical.choose
        (⟨(z, beta), rfl⟩ : e (z, beta) ∈ Set.range e) = (z, beta) := by
      apply e.injective
      exact Classical.choose_spec
        (⟨(z, beta), rfl⟩ : e (z, beta) ∈ Set.range e)
    rw [hPair]
  simpa only [hd] using hbeta

/-! The powerset-size bound supplies the preceding injection.  The subtype
of supports has no more elements than the full predicate type, and multiplying
that bound by the infinite cardinal `theta` does not enlarge it. -/
theorem localizedScaleSupport_product_embedding_of_mk_predicates_le
    {A : I → Cardinal.{u}}
    {J : Ideal I}
    {theta : Cardinal.{u}}
    (hThetaInfinite : Cardinal.aleph0 <= theta)
    (hPower : Cardinal.mk (I -> Prop) <=
      theta) :
    Nonempty (LocalizedScaleSupport A J theta ×
        (length theta).Level ↪
      (length theta).Level) := by
  have hSupport :
      Cardinal.mk (LocalizedScaleSupport A J theta) <=
        theta :=
    (Cardinal.mk_subtype_le _).trans hPower
  change Cardinal.mk (LocalizedScaleSupport A J theta ×
    (length theta).Level) ≤ Cardinal.mk (length theta).Level
  rw [Cardinal.mk_prod, mk_length_level, Cardinal.lift_id, Cardinal.lift_id]
  exact (Cardinal.mul_le_max_of_aleph0_le_right hThetaInfinite).trans
    (max_le hSupport le_rfl)

/-! Hence the cardinality bound on the set of predicates constructs the
absorbing family itself.  This is the enumeration step of Jech 24.12, with
one chosen cofinal scale for each positive support. -/
theorem exists_localizedScaleAbsorbingFamily_of_mk_predicates_le
    {A : I → Cardinal.{u}}
    {J : Ideal I}
    {theta : Cardinal.{u}}
    (hThetaInfinite : Cardinal.aleph0 <= theta)
    (hPower : Cardinal.mk (I -> Prop) <=
      theta)
    (d0 : ProductElement (frame A J)) :
    exists d : (length theta).Level ->
        ProductElement (frame A J),
      LocalizedScaleAbsorbingFamily A J theta d := by
  obtain ⟨e⟩ := localizedScaleSupport_product_embedding_of_mk_predicates_le
    hThetaInfinite hPower
  exact exists_localizedScaleAbsorbingFamily_of_supportEmbedding d0 e

theorem trichotomy_of_exactUpperBounds_of_absorbingFamily
    {A : I → Cardinal.{u}}
    {J : Ideal I}
    {theta : Cardinal.{u}}
    (hThetaRegular : Cardinal.IsRegular theta)
    (hDirected : (frame A J).PointwiseStrictDirectedBelow theta)
    (hExact : ExactPrinciple A J theta)
    (hExactLocalized : forall X : I -> Prop,
      (J.localize X).IsProper ->
      ExactPrinciple A (J.localize X) theta)
    (d : (length theta).Level ->
      ProductElement (frame A J))
    (hAbsorb : LocalizedScaleAbsorbingFamily A J theta d) :
    (frame A J).PointwiseStrictDirectedBelow (Order.succ theta) \/
      Nonempty (PointwiseStrictScale
        (frame A J) (length theta)) \/
      exists X Y : I -> Prop,
        (forall k, X k \/ Y k) /\
        (J.localize X).IsProper /\
        (J.localize Y).IsProper /\
        Nonempty (PointwiseStrictScale
          (frame A (J.localize X))
          (length theta)) /\
        (frame A (J.localize Y)).PointwiseStrictDirectedBelow
          (Order.succ theta) := by
  classical
  rcases pointwiseStrictDirectedBelow_succ_or_scale_or_localizedScale
      hThetaRegular hDirected hExact with hSucc | hGlobal | hInitialLocal
  · exact Or.inl hSucc
  · exact Or.inr (Or.inl hGlobal)
  · obtain ⟨Z, hZProper, ⟨tZ⟩⟩ := hInitialLocal
    obtain ⟨s⟩ := pointwiseStrictDominatingSequence_of_directedBelow
      hThetaRegular hDirected d
    obtain ⟨f, hf⟩ := hExact s.seq s.increasing
    let alpha0 : (length theta).Level :=
      Ordinal.ToType.mk ⟨0, hThetaRegular.ord_pos⟩
    have contradictScale
        (Z : I -> Prop)
        (hZProper : (J.localize Z).IsProper)
        (p : ProductElement (frame A (J.localize Z)))
        (hUpper : (frame A (J.localize Z)).IsPointwiseStrictUpperBound
          s.seq p)
        (t : PointwiseStrictScale
          (frame A (J.localize Z))
          (length theta)) : False := by
      apply t.not_exists_pointwiseStrictUpperBound hZProper
      refine ⟨p, ?_⟩
      intro alpha
      obtain ⟨beta, htb⟩ := hAbsorb Z hZProper t alpha
      have hds : (frame A (J.localize Z)).eventuallyPointwiseLt
          (d beta) (s.seq beta) :=
        (frame A J).eventuallyPointwiseLt_withLargerIdeal
          (J.localize Z) (J.le_localize Z) (s.dominates beta)
      exact (frame A (J.localize Z)).eventuallyPointwiseLt_trans
        ((frame A (J.localize Z)).eventuallyLe_eventuallyPointwiseLt_trans
          htb hds)
        (hUpper beta)
    rcases Exact.decomposition
        alpha0 hf with hBound | hCofinal | hSplit
    · obtain ⟨p, hp⟩ := hBound
      have hJZ : Ideal.Le J (J.localize Z) := J.le_localize Z
      have hpZ :
          (frame A (J.localize Z)).IsPointwiseStrictUpperBound
            s.seq p := fun beta =>
        (frame A J).eventuallyPointwiseLt_withLargerIdeal
          (J.localize Z) hJZ (hp beta)
      exact False.elim
        (contradictScale Z hZProper p hpZ tZ)
    · exact Or.inr (Or.inl ⟨{
        seq := s.seq
        increasing := s.increasing
        cofinal := hCofinal }⟩)
    · obtain ⟨Y, hYProper, hXProper, ⟨p, hpY⟩, hCofinalX⟩ := hSplit
      let X : I -> Prop := fun k => Not (Y k)
      have hJX : Ideal.Le J (J.localize X) := J.le_localize X
      have hJY : Ideal.Le J (J.localize Y) := J.le_localize Y
      have hDirectedY :
          (frame A (J.localize Y)).PointwiseStrictDirectedBelow
            theta := by
        have hRaw :=
          ReducedProductFrame.PointwiseStrictDirectedBelow.withLargerIdeal
            hDirected (J.localize Y) hJY
        simpa only [ReducedProductFrame.withIdeal, frame] using! hRaw
      have hExactY := hExactLocalized Y hYProper
      rcases pointwiseStrictDirectedBelow_succ_or_scale_or_localizedScale
          hThetaRegular hDirectedY hExactY with hSuccY | hScaleY | hNested
      · right
        right
        refine ⟨X, Y, ?_, hXProper, hYProper, ?_, hSuccY⟩
        · intro k
          by_cases hk : Y k
          · exact Or.inr hk
          · exact Or.inl hk
        · exact ⟨{
            seq := s.seq
            increasing := by
              intro alpha beta hab
              have hRaw :=
                (frame A J).eventuallyPointwiseLt_withLargerIdeal
                  (J.localize X) hJX (s.increasing hab)
              simpa only [ReducedProductFrame.withIdeal, frame] using! hRaw
            cofinal := hCofinalX }⟩
      · obtain ⟨tY⟩ := hScaleY
        exact False.elim
          (contradictScale Y hYProper p hpY tY)
      · obtain ⟨W, hWProper, ⟨tW⟩⟩ := hNested
        let ZW : I -> Prop := fun k => Y k /\ W k
        have hEq : (J.localize Y).localize W = J.localize ZW := by
          exact J.localize_localize Y W
        rw [hEq] at hWProper tW
        have hYK : Ideal.Le (J.localize Y) (J.localize ZW) := by
          have hRaw := (J.localize Y).le_localize W
          rwa [hEq] at hRaw
        have hpK :
            (frame A (J.localize ZW)).IsPointwiseStrictUpperBound
            s.seq p := fun beta =>
          (frame A (J.localize Y)).eventuallyPointwiseLt_withLargerIdeal
            (J.localize ZW) hYK (hpY beta)
        exact False.elim
          (contradictScale ZW hWProper p hpK tW)
theorem trichotomy_of_exactUpperBounds_of_mk_predicates_le
    {A : I → Cardinal.{u}}
    {J : Ideal I}
    {theta : Cardinal.{u}}
    (hThetaRegular : Cardinal.IsRegular theta)
    (hPower : Cardinal.mk (I -> Prop) <=
      theta)
    (hDirected : (frame A J).PointwiseStrictDirectedBelow theta)
    (hExact : ExactPrinciple A J theta)
    (hExactLocalized : forall X : I -> Prop,
      (J.localize X).IsProper ->
      ExactPrinciple A (J.localize X) theta)
    (d0 : ProductElement (frame A J)) :
    (frame A J).PointwiseStrictDirectedBelow (Order.succ theta) \/
      Nonempty (PointwiseStrictScale
        (frame A J) (length theta)) \/
      exists X Y : I -> Prop,
        (forall k, X k \/ Y k) /\
        (J.localize X).IsProper /\
        (J.localize Y).IsProper /\
        Nonempty (PointwiseStrictScale
          (frame A (J.localize X))
          (length theta)) /\
        (frame A (J.localize Y)).PointwiseStrictDirectedBelow
          (Order.succ theta) := by
  obtain ⟨d, hd⟩ := exists_localizedScaleAbsorbingFamily_of_mk_predicates_le
    hThetaRegular.aleph0_le hPower d0
  exact trichotomy_of_exactUpperBounds_of_absorbingFamily
    hThetaRegular hDirected hExact hExactLocalized d hd

theorem pointwiseStrictDirectedBelow_succ_of_isSingular
    {A : I → Cardinal.{u}} {J : Ideal I}
    {theta : Cardinal.{u}} (hSingular : Cardinal.IsSingular theta)
    (hDirected : (frame A J).PointwiseStrictDirectedBelow theta) :
    (frame A J).PointwiseStrictDirectedBelow (Order.succ theta) := by
  classical
  apply pointwiseStrictDirectedBelow_succ_of_directedAt
    (Cardinal.aleph0_pos.trans_le hSingular.aleph0_le) hDirected
  intro d
  let L := theta.ord.ToType
  letI : Nonempty L := ⟨Ordinal.ToType.mk ⟨0,
    Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le hSingular.aleph0_le)⟩⟩
  letI : NoMaxOrder L := Cardinal.noMaxOrder hSingular.aleph0_le
  obtain ⟨S, hSCofinal, hSCard⟩ := Order.exists_cof_eq L
  have hSSmall : Cardinal.mk S < theta := by
    rw [hSCard]
    exact (Ordinal.cof_toType theta.ord).trans_lt hSingular.cof_ord_lt
  have hSmall : forall beta : L, Cardinal.mk {alpha : L // alpha < beta} < theta := by
    intro beta
    have hOrderType : (Cardinal.mk L).ord = Ordinal.type (fun x y : L => x < y) := by
      rw [show Cardinal.mk L = theta from Cardinal.mk_ord_toType theta]
      exact (Ordinal.type_toType theta.ord).symm
    exact (Cardinal.mk_Iio_lt beta hOrderType).trans_eq (Cardinal.mk_ord_toType theta)
  have hBounds : forall beta : S, exists g : ProductElement (frame A J),
      forall alpha : {alpha : L // alpha < beta.1},
        (frame A J).eventuallyPointwiseLt (d alpha.1) g := by
    intro beta
    exact hDirected _ (hSmall beta.1) (fun alpha => d alpha.1)
  choose g hg using hBounds
  obtain ⟨b, hb⟩ := hDirected S hSSmall g
  refine ⟨b, ?_⟩
  intro alpha
  obtain ⟨beta, hAlphaBeta⟩ := exists_gt (show L from alpha)
  obtain ⟨gamma, hGamma, hBetaGamma⟩ := hSCofinal beta
  exact (frame A J).eventuallyPointwiseLt_trans
    (hg ⟨gamma, hGamma⟩ ⟨alpha, hAlphaBeta.trans_le hBetaGamma⟩) (hb ⟨gamma, hGamma⟩)

theorem trichotomy
    {A : I → Cardinal.{u}} {J : Ideal I}
    [Infinite I]
    {theta : Cardinal.{u}} (hTheta : Cardinal.IsRegular theta)
    (hPower : (2 : Cardinal.{u}) ^ Cardinal.mk I <
      theta)
    (hDirected : (frame A J).PointwiseStrictDirectedBelow theta)
    (d0 : ProductElement (frame A J)) :
    (frame A J).PointwiseStrictDirectedBelow (Order.succ theta) \/
      Nonempty (PointwiseStrictScale (frame A J) (length theta)) \/
      exists X Y : I -> Prop,
        (forall k, X k \/ Y k) /\ (J.localize X).IsProper /\ (J.localize Y).IsProper /\
        Nonempty (PointwiseStrictScale (frame A (J.localize X))
          (length theta)) /\
        (frame A (J.localize Y)).PointwiseStrictDirectedBelow (Order.succ theta) := by
  have hPred : Cardinal.mk (I → Prop) ≤ theta := by
    rw [Cardinal.mk_arrow, Cardinal.mk_Prop, Cardinal.lift_ofNat, Cardinal.lift_id'.{0, u}]
    exact hPower.le
  have hExact : ∀ K : Ideal I, ExactPrinciple A K theta :=
    fun _ => exact_bound hTheta hPower
  exact trichotomy_of_exactUpperBounds_of_mk_predicates_le
    hTheta hPred hDirected (hExact J) (fun X _ => hExact (J.localize X)) d0

end InfinitaryCombinatorics.PCF
