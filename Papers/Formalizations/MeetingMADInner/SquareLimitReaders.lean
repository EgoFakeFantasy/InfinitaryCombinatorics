import Formalizations.MeetingMADInner.SquareChartSource

/-! # Actual derived limit-root chunks from weak square

At a countable-cofinality predecessor, every club at a point of
uncountable cofinality is strictly shorter than that predecessor.  Its
coherent initial-segment tags form the nested, shared-output family
whose union at each capacity level is a derived closed reader chunk.
The countably many capacity levels cover the relative prefix. -/
namespace Formalizations.MeetingMADInner
open Set Cardinal Ordinal
open InfinitaryCombinatorics InfinitaryCombinatorics.MADTheory
open InfinitaryCombinatorics.MADTheory.ShelahPlate
open InfinitaryCombinatorics.Invariants InfinitaryCombinatorics.PCF
open InfinitaryCombinatorics.DoddJensen PcfProject

variable {κ : Cardinal.{0}} {Y : Set SIndex} {P : Planks Y κ}
variable {I : RootIndex P} {L : ReaderLevels κ} {W : IndexSquare κ}
variable {G : GradedSeeds I L} {A : LocalIndex κ → Set SIndex}
variable (B : SquareChartBook I L W G A)
variable (hA : ∀ x, A x ⊆ P.slab (I.point x).val)

abbrev TagCut (t : SquareTag W L.val) :=
  {x : LocalIndex κ // x < t.point ∧ x ∈ StrictLimitPoints t.C}

noncomputable def earlierTag (t : SquareTag W L.val) (x : TagCut t) : SquareTag W L.val :=
  t.prefix W L.val x.val x.property.1 x.property.2

/-- The chart attached to a smaller accumulation point is literally a
predecessor of the chart attached to any larger accumulation point. -/
theorem earlierTag_pred (t : SquareTag W L.val) {x y : TagCut t} (h : x < y) :
    earlierTag t x ∈ (earlierTag t y).predecessors W L.val := by
  have hxy : x.val < y.val := h
  have hx : x.val ∈ StrictLimitPoints (t.C ∩ Iio y.val) := by
    refine ⟨x.property.2.1,?_⟩
    intro z hz
    obtain ⟨a,ha,hza,hax⟩ := x.property.2.2 z hz
    exact ⟨a,⟨ha,hax.trans hxy⟩,hza,hax⟩
  refine ⟨⟨x.val, hxy, hx⟩,?_⟩
  have he : (t.C ∩ Iio y.val) ∩ Iio x.val = t.C ∩ Iio x.val := by
    rw [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio hxy.le)]
  unfold earlierTag SquareTag.prefix
  simp [he]

/-- The accumulation-point index has the original local cofinality. -/
theorem tagCut_cof (t : SquareTag W L.val) (hc : ℵ₀ < Order.cof (Iio t.point)) :
    Order.cof (TagCut t) = Order.cof (Iio t.point) := by
  let f (x : TagCut t) : Iio t.point := ⟨x.val,x.property.1⟩
  have fm : StrictMono f := fun _ _ h => h
  have hco : IsCofinal (range f) := by
    intro x
    obtain ⟨a,ha,hxa,hat⟩ := ShelahGuessing.acc_between (t.club W L.val).2.1 hc x.property
    exact ⟨f ⟨a,hat,ha⟩,mem_range_self _,hxa.le⟩
  exact Order.cof_congr_of_strictMono fm hco

noncomputable def limitCoords (t : SquareTag W L.val) : Set SIndex :=
  ⋃ x : TagCut t, chartCoords B.system (earlierTag t x)

/-- The exact reuse condition required by the actual global calendar. -/
def DerivedCovered (R : ChartSystem (SquareTag W L.val)) (C : Set SIndex) : Prop :=
  ∀ Z : Set SIndex, Z.Countable → Z ⊆ C →
    ∃ q, Z ⊆ chartCoords R q ∧ chartCoords R q ⊆ C

theorem limitCoords_covered (t : SquareTag W L.val)
    (hc : ℵ₀ < Order.cof (Iio t.point)) : DerivedCovered B.system (limitCoords B t) := by
  intro Z hZ hsub
  have hcf := hc.trans_eq (tagCut_cof t hc).symm
  obtain ⟨x,hx⟩ := coherent_chart_reuse B.system hcf (earlierTag t)
    (fun x y lt => by rw [B.pred_eq]; exact earlierTag_pred t lt) hZ hsub
  refine ⟨earlierTag t x,hx,?_⟩
  exact subset_iUnion (fun a : TagCut t => chartCoords B.system (earlierTag t a)) x

include hA

/-- Every actual chart stays in the local carrier, not merely below its
root. This matters when the source is a recursive subinterval. -/
theorem chartCoords_in_local (t : SquareTag W L.val) : chartCoords B.system t ⊆ Y := by
  induction t using (InvImage.wf B.system.root wellFounded_lt).induction with
  | h t ih =>
    rw [chartCoords_eq]
    rintro x ((hs | hs) | hpre)
    · exact P.sub _ (I.point t.point).property ((hA t.point) (B.slotSource t hs))
    · rw [B.seed_eq] at hs
      obtain ⟨a,ha⟩ := mem_iUnion.mp hs
      exact (G.below a.val t.n ha).1
    · obtain ⟨q,hq⟩ := mem_iUnion.mp hpre
      exact ih q.val (B.system.earlier t q.val q.property) hq

/-- Every derived chart chunk is wholly below the target root. -/
theorem limitCoords_below (t : SquareTag W L.val) :
    limitCoords B t ⊆ Y ∩ Iio (I.point t.point).val := by
  intro x hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp hx
  refine ⟨chartCoords_in_local B hA _ ha,?_⟩
  rcases chartCoords_bound B.system _ ha with hroot | hslot
  · rw [B.root_eq] at hroot
    exact (show x < (I.point a.val).val from hroot).trans
      (show (I.point a.val).val < (I.point t.point).val from I.mono a.property.1)
  · exact P.before _ (I.point a.val).property _ (I.point t.point).property
      (I.mono a.property.1) x ((hA a.val) (B.slotSource _ hslot))

omit hA

/-- A club of cofinality greater than ω at a countable-cofinality
singular predecessor is genuinely smaller than that predecessor. -/
theorem club_small_at_uncountable_cut {β : LocalIndex κ} {C : Set (LocalIndex κ)}
    (hclub : ClubBelow C β) (hord : typeLT C ≤ κ.ord)
    (hcκ : κ.ord.cof = ℵ₀) (hcβ : ℵ₀ < Order.cof (Iio β)) : #C < κ := by
  have hlt : typeLT C < κ.ord := by
    refine hord.lt_of_ne ?_
    intro eq
    have hco := ShelahGuessing.cof_of_trace hclub.1 hclub.2.1
    have hcoC : Order.cof C = ℵ₀ := by rw [← Ordinal.cof_type,eq,hcκ]
    exact hcβ.ne' (hco.trans hcoC)
  exact lt_ord.mp hlt

include hA

/-- The actual countable family of derived closed chunks at each
uncountable-cofinality LIMIT root. Empty low capacity levels require no
reader jobs. No extra disjoint channel is allocated at that target root. -/
theorem singular_limit_prefix (hcκ : κ.ord.cof = ℵ₀) (β : LocalIndex κ)
    (hcβ : ℵ₀ < Order.cof (Iio β)) :
    ∃ C : ℕ → Set SIndex,
      (∀ n, C n ⊆ Y ∩ Iio (I.point β).val) ∧
      (∀ z ∈ Y, z < (I.point β).val → ∃ n, z ∈ C n) ∧
      ∀ n, C n = ∅ ∨ DerivedCovered B.system (C n) := by
  classical
  have hβ := ShelahGuessing.limit_of_cof hcβ.le
  obtain ⟨c,hc⟩ := (W.system β hβ).1
  have hcclub := ((W.system β hβ).2 c hc).1
  have hcsmall := club_small_at_uncountable_cut hcclub ((W.system β hβ).2 c hc).2.1 hcκ hcβ
  let tag (n : ℕ) (h : #c ≤ L.val n) : SquareTag W L.val := ⟨β,c,n,hβ,hc,h⟩
  let C (n : ℕ) : Set SIndex := if h : #c ≤ L.val n then limitCoords B (tag n h) else ∅
  refine ⟨C,?_ ,?_ ,?_⟩
  · intro n
    by_cases h : #c ≤ L.val n
    · simpa only [C,dite_eq_left h] using limitCoords_below B hA (tag n h)
    · simp only [C,dite_eq_right h,empty_subset]
  · intro z hz hzb
    obtain ⟨a,ha,haZ⟩ := P.cover z hz
    obtain ⟨v,hv⟩ := I.onto ⟨a,ha⟩
    have hvβ : v < β := I.mono.lt_iff_lt.mp (show I.point v < I.point β from
      (P.ge a ha z haZ).trans_lt hzb |> fun h => by rwa [hv])
    obtain ⟨a,ha,hva,haβ⟩ := hcclub.2.1.2 v hvβ
    have hza : z < (I.point a).val := by
      apply P.before _ (I.point v).property _ (I.point a).property (I.mono hva)
      simpa only [hv] using haZ
    obtain ⟨n,hn⟩ := G.cover a z hz hza
    obtain ⟨m,hm⟩ := L.cofinal _ hcsmall
    let k := max n m
    have hk : #c ≤ L.val k := hm.le.trans (L.mono (le_max_right _ _))
    obtain ⟨x,hx,hax,hxβ⟩ := ShelahGuessing.acc_between hcclub.2.1 hcβ haβ
    let t := tag k hk
    let q := earlierTag t (⟨x,hxβ,hx⟩ : TagCut t)
    have hseed : z ∈ B.system.seed q := by
      rw [B.seed_eq]
      exact mem_iUnion.mpr ⟨⟨a,ha,hax⟩,G.mono a (le_max_left _ _) hn⟩
    refine ⟨k,?_⟩
    change z ∈ (if h : #c ≤ L.val k then limitCoords B (tag k h) else ∅)
    rw [dite_eq_left hk]
    exact mem_iUnion.mpr ⟨⟨x,hxβ,hx⟩,chartSeed_subset B.system q hseed⟩
  · intro n
    by_cases h : #c ≤ L.val n
    · exact Or.inr (by simpa only [C,dite_eq_left h] using limitCoords_covered B (tag n h) hcβ)
    · exact Or.inl (dite_eq_right h)

end Formalizations.MeetingMADInner

#print axioms Formalizations.MeetingMADInner.earlierTag_pred
#print axioms Formalizations.MeetingMADInner.tagCut_cof
#print axioms Formalizations.MeetingMADInner.limitCoords_covered
#print axioms Formalizations.MeetingMADInner.limitCoords_below
#print axioms Formalizations.MeetingMADInner.singular_limit_prefix