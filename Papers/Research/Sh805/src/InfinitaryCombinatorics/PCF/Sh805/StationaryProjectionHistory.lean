import InfinitaryCombinatorics.PCF.Sh805.StationaryProjection

/-!
# Scales inside a cofinal family and recurrent histories

The selection of a scale works for any cofinal family. A small projection
bound on that family is a separate input for each exact count. In
particular this file does not assume that every cofinal family, or every
preassigned scale, satisfies the projection bounds of a product club.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {δ τ ν : Cardinal.{u}} {a : I → Cardinal.{u}}
  {s : I → Point δ} {F : Point τ → Section a} {e : Point δ}
  {X : Set I} {H : Set (Section a)}

/-- Interleave with the supplied scale. The new sequence stays in H and
strictly dominates the old value at the corresponding index modulo K. -/
theorem RowScale.inside_cofinal {K : Ideal I} (p : RowScale K F)
    (ht : τ.IsRegular) (hc : ∀ v : Section a, ∃ g ∈ H, K.Eventually fun i => v i ≤ g i) :
    ∃ G : Point τ → Section a, RowScale K G ∧ (∀ α, G α ∈ H) ∧
      ∀ α, K.Eventually fun i => F α i < G α i := by
  choose g hg hle using fun α => hc (F α)
  choose d hd using fun α => p.cofinal (g α)
  obtain ⟨r,hr,hskip⟩ := split_order_skip ht d
  have hgt (α) : K.Eventually fun i => F α i < g (r α) i :=
    K.eventually_mono (K.eventually_and (p.inc (hr α)) (hle (r α))) fun _ h =>
      h.1.trans_le h.2
  refine ⟨fun α => g (r α),⟨?_,?_⟩,fun α => hg (r α),hgt⟩
  · intro α β h
    exact K.eventually_mono (K.eventually_and (hd (r α))
      (K.eventually_and (p.inc (hskip α β h)) (hle (r β)))) fun _ w =>
        w.1.trans (w.2.1.trans_le w.2.2)
  intro v
  obtain ⟨α,hα⟩ := p.cofinal v
  exact ⟨α,K.eventually_mono (K.eventually_and hα (hgt α)) fun _ h => h.1.trans h.2⟩

/-- Delete only nonstationary fibers. The inequality on the range is
strict; no such deletion is licensed at equality. -/
theorem stationary_repetition_club {Y : Type u} (ht : τ.IsRegular) (hu : ℵ₀ < τ)
    (f : Point τ → Y) (hs : #(range f) < τ) :
    ∃ D : Set (Point τ), IsClub D ∧
      ∀ α ∈ D, PcfProject.Stationary {β | f β = f α} := by
  have step (y : range f) : ∃ D : Set (Point τ), IsClub D ∧
      ∀ α ∈ D, f α = y.val → PcfProject.Stationary {β | f β = y.val} := by
    by_cases h : PcfProject.Stationary {β | f β = y.val}
    · exact ⟨univ,IsClub.univ,fun _ _ _ => h⟩
    obtain ⟨D,hD,ha⟩ := (not_stationary_iff_exists_club_avoids _).mp h
    exact ⟨D,hD,fun α hα he => (ha α hα he).elim⟩
  choose D hD h using step
  have hco : Order.cof (Point τ) = τ := (Ordinal.cof_toType _).trans ht.cof_ord
  have hlt : lift.{u} #(range f) < lift.{u} (Order.cof (Point τ)) :=
    lift_lt.mpr (hs.trans_eq hco.symm)
  refine ⟨⋂ y, D y,IsClub.iInter (hco.trans_ne hu.ne') hlt hD,?_⟩
  intro α hα
  exact h ⟨f α,mem_range_self α⟩ α (mem_iInter.mp hα _) rfl

/-- Histories are literal restrictions, not equivalence classes modulo a
law on X. -/
def scaleHistory (F : Point τ → Section a) (X : Set I) (α : Point τ) :
    Section (fun i : X => a i.val) := fun i => F α i.val

/-- Histories repeated identically on a stationary set of indices. -/
def stationaryHistories (F : Point τ → Section a) (X : Set I) :
    Set (Section (fun i : X => a i.val)) :=
  {g | PcfProject.Stationary {α | scaleHistory F X α = g}}

/-- The same ordinal club works for all the preassigned small projections.
One intersects clubs, not the stationary sets of repetitions. -/
theorem common_history_club {Y : Type u} (ht : τ.IsRegular) (hu : ℵ₀ < τ)
    (hy : #Y < τ) (X : Y → Set I) (hs : ∀ y, #(range (scaleHistory F (X y))) < τ) :
    ∃ D : Set (Point τ), IsClub D ∧
      ∀ α ∈ D, ∀ y, scaleHistory F (X y) α ∈ stationaryHistories F (X y) := by
  choose D hD h using fun y => stationary_repetition_club ht hu _ (hs y)
  have hco : Order.cof (Point τ) = τ := (Ordinal.cof_toType _).trans ht.cof_ord
  have hlt : lift.{u} #Y < lift.{u} (Order.cof (Point τ)) :=
    lift_lt.mpr (hy.trans_eq hco.symm)
  exact ⟨⋂ y, D y,IsClub.iInter (hco.trans_ne hu.ne') hlt hD,
    fun α hα y => h y α (mem_iInter.mp hα y)⟩

/-- Under the smallness hypothesis, even the stationary repetitions
alone have the required size and are pointwise strictly cofinal. -/
theorem StationaryProjection.repeated_histories (p : StationaryProjection s F e)
    (hx : X ⊆ {i | e < s i}) (ht : τ.IsRegular) (hu : ℵ₀ < τ)
    (hv : Possible (fun i : X => a i.val) ν)
    (hν : ν < τ) (hb : #(range (scaleHistory F X)) ≤ ν) :
    #(stationaryHistories F X) = ν ∧
      ∀ v : Section (fun i : X => a i.val), ∃ g ∈ stationaryHistories F X, ∀ i, v i < g i := by
  obtain ⟨D,hD,h⟩ := stationary_repetition_club ht hu _ (hb.trans_lt hν)
  have hsub : stationaryHistories F X ⊆ range (scaleHistory F X) := by
    intro g hg
    exact stationary_nonempty hg
  have hsub' : scaleHistory F X '' D ⊆ stationaryHistories F X := by
    rintro _ ⟨α,hα,rfl⟩
    exact h α hα
  refine ⟨le_antisymm ((mk_le_mk_of_subset hsub).trans hb)
    ((p.history_lower hx hD hv).trans (mk_le_mk_of_subset hsub')),?_⟩
  intro v
  obtain ⟨α,hα,hd⟩ := p X hx v D hD
  exact ⟨scaleHistory F X α,h α hd,hα⟩

/-- A single selection and a single cutoff, *before* any request for a
subset, possible cofinality or club. A matching upper bound for a given
projection of H is an explicit input, not a conclusion about H. -/
theorem RowScale.controlled_projection [Nonempty (Point δ)]
    (p : RowScale (stationBounded s) F)
    (hd : ℵ₀ ≤ δ) (ht : τ.IsRegular) (hl : δ < τ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, δ < a i)
    (hc : ∀ v : Section a, ∃ g ∈ H, (stationBounded s).Eventually fun i => v i ≤ g i) :
    ∃ (G : Point τ → Section a) (c : Point δ),
      RowScale (stationBounded s) G ∧ (∀ α, G α ∈ H) ∧
      (∀ α, (stationBounded s).Eventually fun i => F α i < G α i) ∧
      StationaryProjection s G c ∧
      ∀ X : Set I, X ⊆ {i | c < s i} → ∀ η, Possible (fun i : X => a i.val) η →
        #((fun g : Section a => (fun i : X => g i.val)) '' H) ≤ η →
        IsGreatest {ρ | Possible (fun i : X => a i.val) ρ} η ∧
        (∀ D : Set (Point τ), IsClub D → #(scaleHistory G X '' D) = η) ∧
        (η < τ → #(stationaryHistories G X) = η ∧
          ∀ v : Section (fun i : X => a i.val),
            ∃ g ∈ stationaryHistories G X, ∀ i, v i < g i) := by
  obtain ⟨G,hG,hmem,hgt⟩ := p.inside_cofinal ht hc
  obtain ⟨c,q⟩ := hG.stationary_projection hd ht hl hr ha
  refine ⟨G,c,hG,hmem,hgt,q,?_⟩
  intro X hx η hv hb
  have hsub : range (scaleHistory G X) ⊆ (fun g : Section a => (fun i : X => g i.val)) '' H := by
    rintro _ ⟨α,rfl⟩
    exact ⟨G α,hmem α,rfl⟩
  have hle := (mk_le_mk_of_subset hsub).trans hb
  have upper (D : Set (Point τ)) : #(scaleHistory G X '' D) ≤ η :=
    (mk_le_mk_of_subset (image_subset_range _ _)).trans hle
  exact ⟨⟨hv,fun _ hρ => (q.history_lower hx IsClub.univ hρ).trans (upper _)⟩,
    fun D hD => le_antisymm (upper D) (q.history_lower hx hD hv),
    fun hη => q.repeated_histories hx ht (hd.trans_lt hl) hv hη hle⟩


/-- Select representatives within a prescribed set of indices using a
true cofinal sequence for the same ideal. -/
private theorem indices_of_cofinal {J : Type u} {v : J → Cardinal.{u}}
    {L : Ideal J} {g : Point τ → Section v} {D : Set (Point τ)}
    (ht : HasTrueCofinality (frame v L) (length ν))
    (hd : ∀ x : Section v, ∃ α ∈ D, L.Eventually fun i => x i < g α i) :
    ∃ A : Set (Point τ), A ⊆ D ∧ #A = ν ∧
      ∀ x : Section v, ∃ α ∈ A, L.Eventually fun i => x i < g α i := by
  obtain ⟨w⟩ := ht.hasScaleWitness
  let h : Point ν → Section v := w.seq
  choose f hf hdom using fun j : Point ν => hd (h j)
  have co (x : Section v) : ∃ α ∈ range f, L.Eventually fun i => x i < g α i := by
    obtain ⟨j,hj⟩ := w.cofinal x
    exact ⟨f j,mem_range_self j,L.eventually_mono (L.eventually_and hj (hdom j))
      fun _ h => h.1.trans_lt h.2⟩
  have lb : ν ≤ #(range f) := by
    apply (mk_length_level ν).symm.trans_le
    apply ht.cardinal_le_of_cofinalFamily (fun α : range f => g α.val)
    intro x
    obtain ⟨α,hα,h⟩ := co x
    exact ⟨⟨α,hα⟩,L.eventually_mono h fun _ hi => hi.le⟩
  exact ⟨range f,fun _ ⟨j,hj⟩ => hj ▸ hf j,
    le_antisymm (mk_range_le.trans_eq (mk_ord_toType _)) lb,co⟩

section HistoryCost

variable {D : Set (Point τ)} {U : Ideal X}

/-- The selects belong to the given club. No global comparison at the cut,
or order compatibility between global and local scale indices, is required. -/
theorem StationaryProjection.cofinal_indices_on (p : StationaryProjection s F e)
    (hx : X ⊆ {i | e < s i}) (hD : IsClub D)
    (ht : HasTrueCofinality (frame (fun i : X => a i.val) U) (length ν)) :
    ∃ A : Set (Point τ), A ⊆ D ∧ #A = ν ∧
      ∀ v : Section (fun i : X => a i.val), ∃ α ∈ A,
        U.Eventually fun i => v i < F α i.val := by
  apply indices_of_cofinal ht
  intro v
  obtain ⟨α,hα,hd⟩ := p X hx v D hD
  exact ⟨α,hd,U.eventually_of_forall hα⟩

/-- A local true cofinality is strictly smaller than the global index length
iff some bounded prefix of a prescribed club is already cofinal for this
same law. The prefix itself is fixed before the local demand, not after it. -/
theorem StationaryProjection.low_length_iff_bounded_indices
    (p : StationaryProjection s F e) (hx : X ⊆ {i | e < s i})
    (hD : IsClub D) (hτ : τ.IsRegular)
    (ht : HasTrueCofinality (frame (fun i : X => a i.val) U) (length ν)) :
    ν < τ ↔ ∃ b : Point τ, ∀ v : Section (fun i : X => a i.val),
      ∃ α ∈ D, α < b ∧ U.Eventually fun i => v i ≤ F α i.val := by
  constructor
  · intro hν
    obtain ⟨A,hAD,hA,hco⟩ := p.cofinal_indices_on hx hD ht
    obtain ⟨b,hb⟩ := strict_bound hτ (hA.trans_lt hν) (Subtype.val : A → Point τ)
    refine ⟨b,fun v => ?_⟩
    obtain ⟨α,hα,h⟩ := hco v
    exact ⟨α,hAD hα,hb ⟨α,hα⟩,U.eventually_mono h fun _ hi => hi.le⟩
  rintro ⟨b,hb⟩
  have hc : (frame (fun i : X => a i.val) U).IsCofinalFamily
      (fun α : Iio b => scaleHistory F X α.val) := by
    intro v
    obtain ⟨α,_,hα,h⟩ := hb v
    exact ⟨⟨α,hα⟩,h⟩
  exact ((mk_length_level ν).symm.trans_le (ht.cardinal_le_of_cofinalFamily _ hc)).trans_lt
    ((mk_Iio_lt b (by simp)).trans_eq (mk_ord_toType τ))

end HistoryCost


section OriginalCut

variable {b : Point δ → Cardinal.{u}} {G : Point τ → Section b}
  {U : Ideal (Point δ)} {S : Set (Point δ)} {i : Point δ} {D : Set (Point τ)}

/-- At the original cut, rather than on a newly chosen ultrafilter, find
an exact-size set of indices in the prescribed club. -/
theorem StationaryProjection.cut_index_cost (p : StationaryProjection id G e)
    (he : e < i) (hU : CutLaw S i U) (hD : IsClub D)
    (ht : HasTrueCofinality (frame b U) (length ν)) :
    ∃ A : Set (Point τ), A ⊆ D ∧ #A = ν ∧
      ∀ v : Section b, ∃ α ∈ A, U.Eventually fun j => v j < G α j := by
  let X := {j : Point δ | e < j}
  apply indices_of_cofinal ht
  intro v
  obtain ⟨α,hα,hd⟩ := p X Subset.rfl (fun j => v j.val) D hD
  exact ⟨α,hd,U.eventually_mono (hU.finalSeg e he) fun j hj => hα ⟨j,hj⟩⟩

/-- Exact test at the cut, including countable-cofinality cuts. Failure
of a bounded original prefix forces the *full* original index length,
not merely an unspecified lower bound. No switch of ultrafilter is made. -/
theorem StationaryProjection.cut_eq_length_iff (p : StationaryProjection id G e)
    (he : e < i) (hU : CutLaw S i U) (hD : IsClub D) (hτ : τ.IsRegular)
    (ht : HasTrueCofinality (frame b U) (length ν)) :
    ν = τ ↔ ∀ c : Point τ, ∃ g : Section b, ∀ α ∈ D, α < c →
      U.Eventually fun j => G α j < g j := by
  obtain ⟨A,hAD,hA,co⟩ := p.cut_index_cost he hU hD ht
  have hle : ν ≤ τ := hA.symm.trans_le ((mk_set_le A).trans_eq (mk_ord_toType _))
  constructor
  · rintro rfl c
    let H := D ∩ Iio c
    have hH : #H < ν := (mk_le_mk_of_subset (inter_subset_right (s := D) (t := Iio c))).trans_lt
      ((mk_Iio_lt c (by simp)).trans_eq (mk_ord_toType ν))
    have hn : ¬ (frame b U).IsCofinalFamily (fun α : H => G α.val) :=
      fun h => hH.not_ge ((mk_length_level ν).symm.trans_le (ht.cardinal_le_of_cofinalFamily _ h))
    change ¬ ∀ g : Section b, ∃ α : H, U.Eventually (fun j => g j ≤ G α.val j) at hn
    push Not at hn
    obtain ⟨g,hg⟩ := hn
    refine ⟨g,fun α hd hl => ?_⟩
    exact U.eventually_mono
      ((hU.ultra.eventually_or_eventually_not (fun j => g j ≤ G α j)).resolve_left
        (hg ⟨α,hd,hl⟩)) fun _ hj => lt_of_not_ge hj
  intro h
  apply le_antisymm hle
  by_contra! hl
  obtain ⟨c,hc⟩ := strict_bound hτ (hA.trans_lt hl) (Subtype.val : A → Point τ)
  obtain ⟨g,hg⟩ := h c
  obtain ⟨α,ha,hα⟩ := co g
  exact hU.ultra.isProper.not_eventually_false (U.eventually_mono
    (U.eventually_and hα (hg α (hAD ha) (hc ⟨α,ha⟩))) fun _ h => h.1.asymm h.2)


/-- For an arbitrary proposed threshold (which need not equal the global
scale length), the original law reads below it exactly when a sparse
subset of *this preassigned club* dominates its other scale values.
No arbitrary external caps occur in the test. -/
theorem StationaryProjection.cut_low_iff_sparse_indices (p : StationaryProjection id G e)
    (he : e < i) (hU : CutLaw S i U) (hD : IsClub D)
    (ht : HasTrueCofinality (frame b U) (length ν)) (ζ : Cardinal.{u}) :
    ν < ζ ↔ ∃ A : Set (Point τ), A ⊆ D ∧ #A < ζ ∧
      ∀ α ∈ D, ∃ β ∈ A, U.Eventually fun j => G α j ≤ G β j := by
  constructor
  · intro hν
    obtain ⟨A,hAD,hA,co⟩ := p.cut_index_cost he hU hD ht
    refine ⟨A,hAD,hA.trans_lt hν,fun α _ => ?_⟩
    obtain ⟨β,hβ,h⟩ := co (G α)
    exact ⟨β,hβ,U.eventually_mono h fun _ hi => hi.le⟩
  rintro ⟨A,_,hA,hdom⟩
  have co : (frame b U).IsCofinalFamily (fun α : A => G α.val) := by
    intro v
    let X := {j : Point δ | e < j}
    obtain ⟨α,hα,hαD⟩ := p X Subset.rfl (fun j => v j.val) D hD
    obtain ⟨β,hβ,h⟩ := hdom α hαD
    exact ⟨⟨β,hβ⟩,U.eventually_mono (U.eventually_and (hU.finalSeg e he) h)
      fun j hj => (hα ⟨j,hj.1⟩).le.trans hj.2⟩
  exact ((mk_length_level ν).symm.trans_le (ht.cardinal_le_of_cofinalFamily _ co)).trans_lt hA

end OriginalCut


section CommonSupport

variable {D : Set (Point τ)}

/-- The same selected indices are cofinal pointwise, hence suffice for
every law on this support. Unlike a cardinal bound on the entire
history image, this exact selection costs only the order cofinality. -/
theorem StationaryProjection.pointwise_index_cost (p : StationaryProjection s F e)
    (hx : X ⊆ {i | e < s i}) (hD : IsClub D) :
    ∃ A : Set (Point τ), A ⊆ D ∧ #A = Order.cof (Section (fun i : X => a i.val)) ∧
      ∀ v : Section (fun i : X => a i.val), ∃ α ∈ A, ∀ i : X, v i < F α i.val := by
  obtain ⟨H,hH,hcard⟩ := Order.exists_cof_eq (Section (fun i : X => a i.val))
  choose f hf hD' using fun g : H => p X hx g.val D hD
  have co (v : Section (fun i : X => a i.val)) :
      ∃ α ∈ range f, ∀ i : X, v i < F α i.val := by
    obtain ⟨g,hg,hv⟩ := hH v
    exact ⟨f ⟨g,hg⟩,mem_range_self _,fun i => (hv i).trans_lt (hf ⟨g,hg⟩ i)⟩
  have hco : IsCofinal (range (fun α : range f => scaleHistory F X α.val)) := by
    intro v
    obtain ⟨α,hα,h⟩ := co v
    exact ⟨scaleHistory F X α,⟨⟨α,hα⟩,rfl⟩,fun i => (h i).le⟩
  exact ⟨range f,fun _ ⟨g,hg⟩ => hg ▸ hD' g,
    le_antisymm (mk_range_le.trans_eq hcard) ((Order.cof_le hco).trans mk_range_le),co⟩

/-- A single set below the threshold works for every law: this is
equivalent to a bound on *all* possible cofinalities, not a bound on
one reading. The progressive, nonempty support is essential in using
attainment of the pointwise cofinality by a genuine ultrafilter. -/
theorem StationaryProjection.all_low_iff_sparse_pointwise [Nonempty X]
    (p : StationaryProjection s F e) (hx : X ⊆ {i | e < s i}) (hD : IsClub D)
    (hr : ∀ i : X, (a i.val).IsRegular) (hp : ∀ i : X, #X < a i.val)
    (ζ : Cardinal.{u}) :
    (∀ ν, Possible (fun i : X => a i.val) ν → ν < ζ) ↔
      ∃ A : Set (Point τ), A ⊆ D ∧ #A < ζ ∧ ∀ α ∈ D,
        ∃ β ∈ A, ∀ i : X, F α i.val ≤ F β i.val := by
  constructor
  · intro h
    obtain ⟨A,hAD,hA,hco⟩ := p.pointwise_index_cost hx hD
    refine ⟨A,hAD,hA.trans_lt (h _ (pointwise_maximum hr hp).1),fun α _ => ?_⟩
    obtain ⟨β,hβ,hb⟩ := hco (scaleHistory F X α)
    exact ⟨β,hβ,fun i => (hb i).le⟩
  rintro ⟨A,_,hA,h⟩ ν hν
  have hc : IsCofinal (range (fun α : A => scaleHistory F X α.val)) := by
    intro v
    obtain ⟨α,hv,hα⟩ := p X hx v D hD
    obtain ⟨β,hβ,hb⟩ := h α hα
    exact ⟨scaleHistory F X β,⟨⟨β,hβ⟩,rfl⟩,fun i => (hv i).le.trans (hb i)⟩
  exact (hν.le_pointwise.trans ((Order.cof_le hc).trans mk_range_le)).trans_lt hA

/-- One bounded prefix, chosen before every local demand, works
simultaneously on a small family of potentially overlapping supports.
Each support may prescribe its own club of scale indices. -/
theorem StationaryProjection.common_bounded_indices
    {Y : Type u} (p : StationaryProjection s F e) (hτ : τ.IsRegular)
    (hy : #Y < τ) (T : Y → Set I) (hT : ∀ y, T y ⊆ {i | e < s i})
    (D : Y → Set (Point τ)) (hD : ∀ y, IsClub (D y)) :
    (∀ y, Order.cof (Section (fun i : T y => a i.val)) < τ) ↔
      ∃ c : Point τ, ∀ y, ∀ v : Section (fun i : T y => a i.val),
        ∃ α ∈ D y, α < c ∧ ∀ i : T y, v i < F α i.val := by
  constructor
  · intro h
    choose A hAD hA hco using fun y => p.pointwise_index_cost (hT y) (hD y)
    choose b hb using fun y => strict_bound hτ ((hA y).trans_lt (h y))
      (Subtype.val : A y → Point τ)
    obtain ⟨c,hc⟩ := strict_bound hτ hy b
    refine ⟨c,fun y v => ?_⟩
    obtain ⟨α,hα,hv⟩ := hco y v
    exact ⟨α,hAD y hα,(hb y ⟨α,hα⟩).trans (hc y),hv⟩
  rintro ⟨c,h⟩ y
  have hc : IsCofinal (range (fun α : Iio c => scaleHistory F (T y) α.val)) := by
    intro v
    obtain ⟨α,_,hα,hv⟩ := h y v
    exact ⟨scaleHistory F (T y) α,⟨⟨α,hα⟩,rfl⟩,fun i => (hv i).le⟩
  exact ((Order.cof_le hc).trans mk_range_le).trans_lt
    ((mk_Iio_lt c (by simp)).trans_eq (mk_ord_toType τ))

end CommonSupport

end InfinitaryCombinatorics.PCF
