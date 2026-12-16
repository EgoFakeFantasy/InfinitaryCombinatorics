import InfinitaryCombinatorics.PCF.RowCut
import InfinitaryCombinatorics.PCF.Sh805.ScaleCuts

/-!
# Common landings for split and prescribed scales

The split construction uses the indicated inner laws. The separate scale
is compared on a club of cuts, not identified with the split scale.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
open OrdinalProduct
universe u

section SplitCellLift

variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}

theorem SplitLaw.cell_iff (w : SplitLaw J D E π) (P : I → X → Prop) :
    ((J.fubini D).Eventually fun x => P (π x) x) ↔
      J.Eventually fun i => (D i).Eventually (P i) := by
  constructor
  · intro h
    apply J.eventually_mono (J.eventually_and w.large
      (show J.Eventually (fun i => (D i).Eventually fun x => P (π x) x) from h))
    intro i hi
    exact (D i).eventually_mono ((D i).eventually_and (w.cells i hi.1) hi.2)
      fun x hx => hx.1 ▸ hx.2
  intro h
  apply J.eventually_mono (J.eventually_and w.large h)
  intro i hi
  apply (D i).eventually_mono ((D i).eventually_and (w.cells i hi.1) hi.2)
  rintro x ⟨hx,hp⟩
  exact (congrArg (fun y => P y x) hx).symm ▸ hp

/-- No replacement of the supplied family by independently chosen
cofinal sequences. -/
structure SplitScales (J : Ideal I) (D : I → Ideal X) (E : Set I) (π : X → I)
    {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    (s : ∀ i, Point (a i) → Section b) : Prop extends SplitLaw J D E π where
  rows : ∀ i ∈ E, RowScale (D i) (s i)

def flattenTerm (π : X → I) (s : ∀ i, Point (a i) → Section b)
    (z : Section a) : Section b := fun x => s (π x) (z (π x)) x

def flattenScale (π : X → I) (s : ∀ i, Point (a i) → Section b)
    (f : Point τ → Section a) (y : Point τ) : Section b := flattenTerm π s (f y)

theorem SplitScales.compare (w : SplitScales J D E π s) (t u : Section a) :
    LtMod (J.fubini D) (sectionOrd (flattenTerm π s t)) (sectionOrd (flattenTerm π s u)) ↔
      LtMod J (sectionOrd t) (sectionOrd u) := by
  rw [show LtMod (J.fubini D) (sectionOrd (flattenTerm π s t)) (sectionOrd (flattenTerm π s u))
        ↔ J.Eventually (fun i => LtMod (D i) (ordinalRows (s i) (t i)) (ordinalRows (s i) (u i)))
      from w.cell_iff (fun i x => ordinalRows (s i) (t i) x < ordinalRows (s i) (u i) x)]
  constructor
  · intro h
    exact J.eventually_mono (J.eventually_and w.large h) fun i hi =>
      Ordinal.ToType.mk.symm.strictMono ((w.rows i hi.1).index_lt (w.inner i hi.1) hi.2)
  intro h
  exact J.eventually_mono (J.eventually_and w.large h) fun i hi =>
    (w.rows i hi.1).ord_inc (Ordinal.ToType.mk.symm.lt_iff_lt.mp hi.2)

theorem SplitScales.flatten [Nonempty (Point τ)]
    (w : SplitScales J D E π s) (p : RowScale J f) :
    RowScale (J.fubini D) (flattenScale π s f) := by
  classical
  refine ⟨fun _ _ h => ?_,?_⟩
  · exact (J.fubini D).eventually_mono ((w.compare _ _).mpr (p.ord_inc h))
      fun _ h' => ordinalRows_lt_iff.mp h'
  intro d
  have hb (i) : ∃ t : Point (a i), i ∈ E → (D i).Eventually fun x => d x < s i t x := by
    by_cases hi : i ∈ E
    · obtain ⟨t,ht⟩ := (w.rows i hi).cofinal d
      exact ⟨t,fun _ => ht⟩
    exact ⟨f (Classical.choice ‹Nonempty (Point τ)›) i,fun h => (hi h).elim⟩
  choose t ht using hb
  obtain ⟨z,hz⟩ := p.cofinal t
  refine ⟨z,(w.cell_iff (fun i x => d x < s i (f z i) x)).mpr ?_⟩
  apply J.eventually_mono (J.eventually_and w.large hz)
  intro i hi
  exact (D i).eventually_mono ((D i).eventually_and (ht i hi.1) ((w.rows i hi.1).inc hi.2))
    fun _ h => h.1.trans h.2

def SplitBoundary (J : Ideal I) (D : I → Ideal X)
    (s : ∀ i, Point (a i) → Section b) (z : Section a) (g : X → Ordinal.{u}) : Prop :=
  J.Eventually fun i => ∀ t, t < z i ↔ LtMod (D i) (ordinalRows (s i) t) g

theorem SplitScales.boundary [Nonempty (Iio α)]
    (w : SplitScales J D E π s) (p : RowScale J f)
    (h : ScaleCut (J.fubini D) (flattenScale π s f) α g) :
    ∃ z, SplitBoundary J D s z g := by
  let _ : Nonempty (Point τ) := ⟨α⟩
  have hl := (ExactUpper.least h).2 (ordinalRows (flattenScale π s f) α)
    fun y => (w.flatten p).ord_inc y.property
  have ht := (w.cell_iff (fun i x => g x ≤ ordinalRows (s i) (f α i) x)).mp hl
  have hstep (i) : ∃ z, i ∈ E → ((D i).Eventually fun x => g x ≤ ordinalRows (s i) (f α i) x) →
      ∀ t, t < z ↔ LtMod (D i) (ordinalRows (s i) t) g := by
    by_cases hi : i ∈ E ∧ ((D i).Eventually fun x => g x ≤ ordinalRows (s i) (f α i) x)
    · obtain ⟨z,hz⟩ := (w.rows i hi.1).first_failure (w.inner i hi.1) hi.2
      exact ⟨z,fun _ _ => hz⟩
    exact ⟨f α i,fun h h' => (hi ⟨h,h'⟩).elim⟩
  choose z hz using hstep
  exact ⟨z,J.eventually_mono (J.eventually_and w.large ht) fun i hi => hz i hi.1 hi.2⟩

theorem SplitScales.boundary_test (w : SplitScales J D E π s)
    (hz : SplitBoundary J D s z g) (u : Section a) :
    LtMod (J.fubini D) (sectionOrd (flattenTerm π s u)) g ↔
      LtMod J (sectionOrd u) (sectionOrd z) := by
  have he := w.cell_iff fun i x => ordinalRows (s i) (u i) x < g x
  constructor
  · intro h
    exact J.eventually_mono (J.eventually_and hz (he.mp h)) fun i hi =>
      Ordinal.ToType.mk.symm.strictMono ((hi.1 (u i)).mpr hi.2)
  intro h
  exact he.mpr (J.eventually_mono (J.eventually_and hz h) fun i hi =>
    (hi.1 _).mp (Ordinal.ToType.mk.symm.lt_iff_lt.mp hi.2))

theorem SplitScales.outer (w : SplitScales J D E π s)
    (h : ScaleCut (J.fubini D) (flattenScale π s f) α g)
    (hz : SplitBoundary J D s z g) :
    ScaleCut J f α (sectionOrd z) := by
  classical
  refine ⟨fun y => (w.boundary_test hz (f y.val)).mp (h.1 y),?_⟩
  intro d hd
  let u : Section a := fun i => if h : d i < sectionOrd z i then
    Ordinal.ToType.mk ⟨d i,h.trans (Ordinal.ToType.mk.symm (z i)).property⟩ else z i
  have he : J.Eventually fun i => sectionOrd u i = d i := by
    apply J.eventually_mono hd
    intro i hi
    change (Ordinal.ToType.mk.symm (u i)).val = d i
    dsimp only [u]
    split
    · rw [OrderIso.symm_apply_apply]
    · contradiction
  have hu : LtMod J (sectionOrd u) (sectionOrd z) :=
    J.eventually_mono (J.eventually_and he hd) fun _ h => h.1.trans_lt h.2
  obtain ⟨y,hy⟩ := h.2 _ ((w.boundary_test hz u).mpr hu)
  exact ⟨y,J.eventually_mono (J.eventually_and he ((w.compare u (f y.val)).mp hy))
    fun _ h => h.1.symm.trans_lt h.2⟩

theorem SplitBoundary.upper (hz : SplitBoundary J D s z g) :
    J.Eventually fun i => OrdinalProduct.Upper (D i)
      (fun y : Iio (z i) => ordinalRows (s i) y.val) g :=
  J.eventually_mono hz fun _ h y => (h _).mp y.property

/-- At a failed site take a witness against cofinality. At a successful
one take a fixed earlier term. No completeness assumption on J. -/
theorem SplitScales.inner_exact [Nonempty (Iio α)] (w : SplitScales J D E π s)
    (h : ScaleCut (J.fubini D) (flattenScale π s f) α g)
    (hz : SplitBoundary J D s z g) :
    J.Eventually fun i => ScaleCut (D i) (s i) (z i) g := by
  classical
  let y₀ : Iio α := Classical.choice ‹Nonempty (Iio α)›
  have h₀ := (w.cell_iff fun i x => ordinalRows (s i) (f y₀.val i) x < g x).mp (h.1 y₀)
  have step (i) : ∃ d : X → Ordinal.{u},
      (LtMod (D i) (ordinalRows (s i) (f y₀.val i)) g → LtMod (D i) d g) ∧
      (∀ u < z i, LtMod (D i) d (ordinalRows (s i) u) →
        ∀ v, LtMod (D i) v g → ∃ y : Iio (z i), LtMod (D i) v (ordinalRows (s i) y.val)) := by
    by_cases hp : ∀ v, LtMod (D i) v g → ∃ y : Iio (z i), LtMod (D i) v (ordinalRows (s i) y.val)
    · exact ⟨_,id,fun _ _ _ => hp⟩
    push Not at hp
    obtain ⟨v,hv,hn⟩ := hp
    exact ⟨v,fun _ => hv,fun u hu h => (hn ⟨u,hu⟩ h).elim⟩
  choose d hd using step
  have hl : LtMod (J.fubini D) (fun x => d (π x) x) g :=
    (w.cell_iff fun i x => d i x < g x).mpr
      (J.eventually_mono h₀ fun i hi => (hd i).1 hi)
  obtain ⟨y,hy⟩ := h.2 _ hl
  have hc := (w.cell_iff fun i x => d i x < ordinalRows (s i) (f y.val i) x).mp hy
  have hu := (w.boundary_test hz (f y.val)).mp (h.1 y)
  apply J.eventually_mono (J.eventually_and hz.upper (J.eventually_and hu hc))
  rintro i ⟨hb,ht,hl'⟩
  exact ⟨hb,(hd i).2 (f y.val i) (Ordinal.ToType.mk.symm.lt_iff_lt.mp ht) hl'⟩

/-- A single application of the stationary cut theorem to the actual
composite yields simultaneous exactness. No intersection of stationary
sets, and no post-selection splice of any scale. -/
theorem SplitScales.stationary_landing [Infinite X]
    (w : SplitScales J D E π s) (p : RowScale J f)
    (hr : ∀ x, (b x).IsRegular) (ht : τ.IsRegular)
    (hm : χ.IsSingular) (hi : #X < χ)
    (hk : ∀ ρ < χ, (J.fubini D).Eventually fun x => ρ < b x)
    (hv : ν.IsRegular) (hg : χ < ν) (hl : ν < τ) :
    PcfProject.Stationary {α : Point τ | Order.cof (Iio α) = ν ∧
      ∃ (g : X → Ordinal.{u}) (z : Section a),
        ScaleCut (J.fubini D) (flattenScale π s f) α g ∧
        (∀ ρ < χ, (J.fubini D).Eventually fun x => ρ < (g x).cof) ∧
        SplitBoundary J D s z g ∧ ScaleCut J f α (sectionOrd z) ∧
        J.Eventually fun i => ScaleCut (D i) (s i) (z i) g} := by
  let _ := point_nonempty ht
  refine PcfProject.stationary_mono ?_ ((w.flatten p).stationary_cuts hr ht hm hi hk hv hg hl)
  rintro α ⟨hα,g,hg,hc⟩
  let _ := Cardinal.noMaxOrder hv.aleph0_le
  obtain ⟨u⟩ := point_nonempty hv
  obtain ⟨q,_,_⟩ := fundamental hα.symm
  let _ : Nonempty (Iio α) := ⟨q u⟩
  obtain ⟨z,hz⟩ := w.boundary p hg
  exact ⟨hα,g,z,hg,hc,hz,w.outer hg hz,w.inner_exact hg hz⟩

/-- Agreement simultaneously for every ordinal candidate. The club
depends on both fixed scales, but not on the endpoint. -/
theorem RowScale.club_cut_iff {L : Ideal X} {v u : Point τ → Section b}
    (p : RowScale L v) (p' : RowScale L u) (ht : τ.IsRegular) (hu : ℵ₀ < τ) :
    ∃ D : Set (Point τ), IsClub D ∧ ∀ α ∈ D, ∀ d,
      ScaleCut L v α d ↔ ScaleCut L u α d := by
  classical
  choose l hl using fun x => p'.cofinal (v x)
  choose r hr using fun x => p.cofinal (u x)
  obtain ⟨D,hD,hc⟩ := club_closed_below ht hu (fun x => max (l x) (r x))
  refine ⟨D,hD,?_⟩
  intro α hα d
  have h : Interleaved L (fun x : Iio α => ordinalRows v x.val)
      (fun y : Iio α => ordinalRows u y.val) := by
    refine ⟨fun x => ⟨⟨l x.val,(max_lt_iff.mp (hc _ hα _ x.property)).1⟩,?_⟩,
      fun y => ⟨⟨r y.val,(max_lt_iff.mp (hc _ hα _ y.property)).2⟩,?_⟩⟩
    · exact L.eventually_mono (hl x.val) fun _ z => Ordinal.ToType.mk.symm.strictMono z
    exact L.eventually_mono (hr y.val) fun _ z => Ordinal.ToType.mk.symm.strictMono z
  exact ⟨fun hv => (ExactUpper.iff_interleaved hv).mpr ⟨h.2,h.1⟩,
    fun hu => (ExactUpper.iff_interleaved hu).mpr h⟩

/-- The composite is auxiliary: even if the ambient scale is supplied
in advance, the very same endpoint occurs at the same outer index. -/
theorem SplitScales.common_landing [Infinite X]
    (w : SplitScales J D E π s) (p : RowScale J f)
    {v : Point τ → Section b} (p' : RowScale (J.fubini D) v)
    (hr : ∀ x, (b x).IsRegular) (ht : τ.IsRegular)
    (hm : χ.IsSingular) (hi : #X < χ)
    (hk : ∀ ρ < χ, (J.fubini D).Eventually fun x => ρ < b x)
    (hv : ν.IsRegular) (hg : χ < ν) (hl : ν < τ) :
    PcfProject.Stationary {α : Point τ | Order.cof (Iio α) = ν ∧
      ∃ (g : X → Ordinal.{u}) (z : Section a),
        ScaleCut (J.fubini D) v α g ∧
        ScaleCut (J.fubini D) (flattenScale π s f) α g ∧
        (∀ ρ < χ, (J.fubini D).Eventually fun x => ρ < (g x).cof) ∧
        SplitBoundary J D s z g ∧ ScaleCut J f α (sectionOrd z) ∧
        J.Eventually fun i => ScaleCut (D i) (s i) (z i) g} := by
  let _ := point_nonempty ht
  have hω := (hv.aleph0_le.trans_lt hl)
  obtain ⟨C,hC,hc⟩ := (w.flatten p).club_cut_iff p' ht hω
  have ha := w.stationary_landing p hr ht hm hi hk hv hg hl
  refine PcfProject.stationary_mono ?_ (stationary_inter_isClub
    (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht hω) ha hC)
  rintro α ⟨⟨hα,g,z,hg,hrest⟩,hα'⟩
  exact ⟨hα,g,z,(hc α hα' g).mp hg,hg,hrest⟩

end SplitCellLift

end InfinitaryCombinatorics.PCF
