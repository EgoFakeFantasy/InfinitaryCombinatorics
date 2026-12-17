import InfinitaryCombinatorics.PCF.SpectralLadderWindows
import InfinitaryCombinatorics.PCF.SpectralAtomReturn
import InfinitaryCombinatorics.PCF.SpectralFrechetOrigin

/-!
# Original Fréchet axes along a normalized ladder

This file consumes the original pushforward of the finite ideal from
`FrechetOrigin`. The inner axes are fixed before choosing the outer cut.
Trace pullback and localization on progressive families suffice, without
a general projection of true cofinalities along arbitrary maps.
Only recurring subfamilies of a given window are asserted, not a single
global trace across windows.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A I : Type u} {c : A → Cardinal.{u}} {a : I → Cardinal.{u}}
    {η μ θ : Cardinal.{u}} {K : Ideal I} {G : Set A}

/-- A true scale on a proper ideal gives a reading on each positive set.
No claim is made that the restriction still carries a scale on the same
index order. -/
theorem onSupport_of_positive_tcf (hr : ∀ i, (a i).IsRegular)
    (he : η.IsRegular) (ht : HasTrueCofinality (frame a K) (length η))
    {T : Set I} (hp : ¬ K.Small (· ∈ T)) : OnSupport a T η := by
  obtain ⟨U,hu,hl,hw⟩ := (SetIdeal.positive_iff_ultra K T).mp hp
  obtain ⟨s⟩ := strict_scale_of_tcf hr ht he
  exact ⟨U,hu,fun h => (hu.small_iff_not_eventually _).mp h hw,
    tcf_of_scale a he ((s.withLargerIdeal U hl).toScale hu.isProper)⟩

variable {b : Point θ → Cardinal.{u}} {f : Point θ → ℕ → A}

private theorem frechet_reading {q : ℕ → A} (hr : ∀ j, (c j).IsRegular)
    (hμ : μ.IsRegular)
    (h : HasTrueCofinality (frame c ((Ideal.finiteSet ℕ).pushforward q)) (length μ)) :
    OnSupport c (range q) μ := by
  apply onSupport_of_positive_tcf hr hμ h
  intro hs
  exact Ideal.finiteSet_isProper ((Ideal.finiteSet ℕ).subset_small hs
    fun n _ => mem_range_self n)

/-- A genuine Fréchet origin is possible on its original coordinates. -/
theorem FrechetOrigin.possible (h : FrechetOrigin c μ η) (hr : ∀ j, (c j).IsRegular) :
    Possible c η := by
  obtain ⟨_,_,hη,q,_,_,_,ht⟩ := h
  obtain ⟨U,hu,_,tc⟩ := frechet_reading hr hη ht
  exact ⟨hη,U,hu,tc⟩

/-- Fix *any* actual Fréchet witnesses before choosing the outer generator.
All sufficiently late rows have at most finitely many original coordinates
outside it. There is no assumption that generators are nested or unsplit. -/
theorem Generates.frechet_tail (hg : Generates c η G) (hθ : θ.IsRegular)
    (hr : ∀ j, (c j).IsRegular) (hp : ∀ j, #A < c j)
    (hb : ∀ i, (b i).IsRegular) (hi : ∀ i, θ < b i)
    (he : η.IsRegular) (ht : HasTrueCofinality
      (frame b (SetIdeal.ofFilter Filter.atTop)) (length η))
    (h : ∀ i, HasTrueCofinality
      (frame c ((Ideal.finiteSet ℕ).pushforward (f i))) (length (b i))) :
    ∃ j, ∀ i ≥ j, (range (f i) \ G).Finite := by
  have : Nonempty (Point θ) := point_nonempty hθ
  have ha (i) : Possible c (b i) := by
    obtain ⟨U,hu,_,tc⟩ := frechet_reading hr (hb i) (h i)
    exact ⟨hb i,U,hu,tc⟩
  have hs : (SetIdeal.ofFilter Filter.atTop : Ideal (Point θ)).Small
      (fun i => OnSupport c Gᶜ (b i)) := by
    by_contra hn
    have hw := onSupport_of_positive_tcf hb he ht (T := {i | OnSupport c Gᶜ (b i)}) hn
    exact hg.not_on_compl hr hp (hw.trace_pullback hr hp ha (fun i =>
      (mk_ord_toType θ).trans_lt (hi i)))
  obtain ⟨j,hj⟩ := Filter.mem_atTop_sets.mp hs
  refine ⟨j,fun i hij => ?_⟩
  have hfin : {n | f i n ∉ G}.Finite := by
    by_contra hn
    exact hj i hij (onSupport_of_positive_tcf hr (hb i) (h i) (T := Gᶜ) hn)
  apply (hfin.image (f i)).subset
  rintro _ ⟨⟨n,rfl⟩,hn⟩
  exact ⟨n,hn,rfl⟩

/-- Stabilize both the finite exception and every later union, by two
uses of the strict inequality #A < θ. -/
private theorem stabilize_frechet [Infinite A] (hθ : θ.IsRegular) (hA : #A < θ)
    (he : ∃ j, ∀ i ≥ j, (range (f i) \ G).Finite) :
    ∃ (D : Set (Point θ)) (F : Finset A) (C : Set A), IsCofinal D ∧
      (∀ i ∈ D, range (f i) \ G = (F : Set A)) ∧
      ∀ j, (⋃ i ∈ D ∩ Ici j, range (f i)) = C := by
  classical
  let P (F : Finset A) := {i | range (f i) \ G = (F : Set A)}
  have hc : IsCofinal (⋃ F, P F) := by
    obtain ⟨j,hj⟩ := he
    intro i
    have hf := hj (max j i) (le_max_left _ _)
    exact ⟨max j i,mem_iUnion.mpr ⟨hf.toFinset,hf.coe_toFinset.symm⟩,le_max_right _ _⟩
  have ho : Order.cof (Point θ) = θ := (Ordinal.cof_toType _).trans hθ.cof_ord
  obtain ⟨F,hF⟩ := isCofinal_of_isCofinal_iUnion hc
    ((mk_finset_of_infinite A).trans_lt (hA.trans_eq ho.symm))
  let Q (u : A) := {i | i ∈ P F ∧ u ∈ range (f i)}
  let C := {u | IsCofinal (Q u)}
  choose stop hstop using fun u : (Cᶜ : Set A) => not_isCofinal_iff.mp u.property
  obtain ⟨z,hz⟩ := strict_bound hθ ((mk_set_le _).trans_lt hA) stop
  let D := P F ∩ Ici z
  have hin (i) (hi : i ∈ D) : range (f i) ⊆ C := by
    intro u hu
    by_contra hn
    have l := hstop ⟨u,hn⟩ i ⟨hi.1,hu⟩
    exact (l.trans (hz _)).not_ge hi.2
  refine ⟨D,F,C,?_,fun _ hi => hi.1,?_⟩
  · intro i
    obtain ⟨k,hk,hk'⟩ := hF (max z i)
    exact ⟨k,⟨hk,(le_max_left _ _).trans hk'⟩,(le_max_right _ _).trans hk'⟩
  · intro j
    apply Subset.antisymm (iUnion₂_subset fun i h => hin i h.1)
    intro u hu
    obtain ⟨i,⟨hi,hw⟩,hle⟩ := (show IsCofinal (Q u) from hu) (max z j)
    exact mem_iUnion₂.mpr ⟨i,⟨⟨hi,(le_max_left _ _).trans hle⟩,
      (le_max_right _ _).trans hle⟩,hw⟩

/-- The trace data retain the *literal* original row ranges, not new axes.
The exceptional points outside G are the same finite set in every row
of D. The union C is unchanged after removing any bounded initial segment
of D and its maximum possible cofinality is exactly η. -/
structure FrechetTrace (c : A → Cardinal.{u}) (f : Point θ → ℕ → A)
    (η : Cardinal.{u}) (G C : Set A) (D : Set (Point θ)) (F : Finset A) : Prop where
  cofinal : IsCofinal D
  common : ∀ i ∈ D, range (f i) \ G = (F : Set A)
  stable : ∀ j, (⋃ i ∈ D ∩ Ici j, range (f i)) = C
  maximum : IsGreatest {ρ | OnSupport c C ρ} η

/-- Transport the exact outer length to one recurring union of the **given**
original axes. No Fubini projection identifying repeated coordinates is used. -/
theorem Generates.frechet_trace [Infinite A] (hg : Generates c η G)
    (hθ : θ.IsRegular) (hA : #A < θ)
    (hr : ∀ j, (c j).IsRegular) (hp : ∀ j, #A < c j)
    (hb : ∀ i, (b i).IsRegular) (hi : ∀ i, θ < b i)
    (he : η.IsRegular) (ht : HasTrueCofinality
      (frame b (SetIdeal.ofFilter Filter.atTop)) (length η))
    (hlo : ∀ i n, c (f i n) < η)
    (h : ∀ i, HasTrueCofinality
      (frame c ((Ideal.finiteSet ℕ).pushforward (f i))) (length (b i))) :
    ∃ C D F, FrechetTrace c f η G C D F := by
  have : Nonempty (Point θ) := point_nonempty hθ
  obtain ⟨D,F,C,hD,hF,hC⟩ := stabilize_frechet hθ hA
    (hg.frechet_tail hθ hr hp hb hi he ht h)
  refine ⟨C,D,F,hD,hF,hC,?_,?_⟩
  · have ha (i) : Possible c (b i) := by
      obtain ⟨U,hu,_,tc⟩ := frechet_reading hr (hb i) (h i)
      exact ⟨hb i,U,hu,tc⟩
    have hsub : D ⊆ {i | OnSupport c C (b i)} := by
      intro i hi'
      apply (frechet_reading hr (hb i) (h i)).mono
      rw [← hC i]
      exact subset_iUnion₂_of_subset i ⟨hi',self_mem_Ici⟩ Subset.rfl
    have pos : OnSupport b D η := by
      apply onSupport_of_positive_tcf hb he ht
      intro hsm
      obtain ⟨j,hj⟩ := Filter.mem_atTop_sets.mp hsm
      obtain ⟨i,hi',hi''⟩ := hD j
      exact hj i hi'' hi'
    exact (pos.mono hsub).trace_pullback hr hp ha fun i =>
      (mk_ord_toType θ).trans_lt (hi i)
  · intro ρ hρ
    rcases OnSupport.split hρ G with hG|hout
    · exact hg.possible_le hr ((possible_restrict_iff hr G).mpr (hG.mono inter_subset_right))
    obtain ⟨j⟩ := ‹Nonempty (Point θ)›
    have hex : C \ G ⊆ (F : Set A) := by
      rintro u ⟨hu,hn⟩
      rw [← hC j] at hu
      obtain ⟨i,hi',hm⟩ := mem_iUnion₂.mp hu
      rw [← hF i hi'.1]
      exact ⟨hm,hn⟩
    obtain ⟨u,hu⟩ := (finite_possible_iff _ (fun u : (F : Set A) => hr u.val) ρ).mp
      ((possible_restrict_iff hr _).mpr (hout.mono hex))
    obtain ⟨i,hi',_⟩ := hD j
    have mem : u.val ∈ range (f i) \ G := by
      rw [hF i hi']
      exact u.property
    obtain ⟨n,hn⟩ := mem.1
    exact (hu.symm.trans_lt (hn ▸ hlo i n : c u.val < η)).le

variable {τ : Cardinal.{u}} {x ℓ : Point τ → Cardinal.{u}}

/-- Choose the original witness axes for the **whole** family before any
cut, window, generator, or ladder is specified. Every later window uses
these exact axes, with the pushed-forward finite ideal of `FrechetOrigin`.
The recurring set D and the finite exception are local to that window. -/
theorem frechet_axes_for_windows (hr : ∀ j, (c j).IsRegular)
    (hp : ∀ j, #A < c j) (ho : ∀ j, FrechetOrigin c (ℓ j) (x j)) :
    ∃ q : Point τ → ℕ → A,
      (∀ j, StrictMono (c ∘ q j) ∧ (∀ n, c (q j n) < ℓ j) ∧
        (∀ υ < ℓ j, ∃ n, υ < c (q j n)) ∧
        HasTrueCofinality (frame c ((Ideal.finiteSet ℕ).pushforward (q j))) (length (x j))) ∧
      ∀ {θ : Cardinal.{u}}, θ.IsRegular → #A < θ → (∀ j, θ < x j) →
        ∀ (d : Point θ → Point τ) (η : Cardinal.{u}) α γ δ β G,
          LadderWindow x d (#A) η α γ δ β → Generates c η G →
          ∃ C D F, FrechetTrace c (q ∘ d) η G C D F := by
  choose q hq using fun j => (ho j).2.2.2
  refine ⟨q,hq,?_⟩
  intro θ hθ hA hi d η α γ δ β G w hg
  obtain ⟨i⟩ := point_nonempty hθ
  have : Infinite A := Infinite.of_injective (q (d i)) (hq _).1.injective.of_comp
  have reg (j) := (ho j).2.2.1
  have he := ((possible_restrict_iff reg (range d)).mpr w.maximum.1).1
  have hlo (k : Point θ) (n) : c ((q ∘ d) k n) < η := by
    have hk : d k ∈ Iio δ := (w.range_sub (mem_range_self k)).2
    exact (((hq (d k)).2.1 n).trans (ho _).2.1).trans
      ((le_csSup Cardinal.bddAbove_of_small (mem_image_of_mem x hk)).trans_lt w.above)
  exact hg.frechet_trace hθ hA hr hp (fun j => reg (d j)) (fun j => hi (d j))
    he w.tcf hlo (fun j => (hq (d j)).2.2.2)

/-- For each tail after stabilizing a trace, choose a small subblock of
the original window ladder. The block has the same maximum and already
covers the entire recurring set C. This is a fresh block, not a claim
about the previous β blocks below the already chosen bound γ. -/
theorem FrechetTrace.localize_window {C : Set A} {D : Set (Point θ)} {F : Finset A}
    {d : Point θ → Point τ} {α γ δ : Point τ} {β : Point θ}
    {q : Point τ → ℕ → A} (h : FrechetTrace c (q ∘ d) η G C D F)
    (w : LadderWindow x d (#A) η α γ δ β)
    (hθ : θ.IsRegular) (hA : ℵ₀ ≤ #A)
    (hr : ∀ j, (c j).IsRegular) (hp : ∀ j, #A < c j)
    (ha : ∀ j, Possible c (x j)) (hi : ∀ j, θ < x j) (t : Point θ) :
    ∃ V ⊆ D ∩ Ici t, #V ≤ #A ∧ (⋃ i ∈ V, range (q (d i))) = C ∧
      IsGreatest {ρ | OnSupport x (d '' V) ρ} η := by
  have : Nonempty (Point θ) := point_nonempty hθ
  have reg (j) := (ha j).1
  have he := ((possible_restrict_iff reg (range d)).mpr w.maximum.1).1
  have hit : OnSupport (x ∘ d) (D ∩ Ici t) η := by
    apply onSupport_of_positive_tcf (fun i => reg (d i)) he w.tcf
    intro hs
    obtain ⟨z,hz⟩ := Filter.mem_atTop_sets.mp hs
    obtain ⟨i,hi',hi''⟩ := h.cofinal (max z t)
    exact hz i ((le_max_left _ _).trans hi'') ⟨hi',(le_max_right _ _).trans hi''⟩
  have small (T : Set (Point θ)) (i) (_ : i ∈ T) : #T < x (d i) :=
    (mk_set_le T).trans_lt ((mk_ord_toType θ).trans_lt (hi (d i)))
  obtain ⟨W,hW,hs,hm⟩ := hit.localize hr hp (fun i => ha (d i)) (small _)
  have cover (u : C) : ∃ i ∈ D ∩ Ici t, u.val ∈ range (q (d i)) := by
    obtain ⟨i,hi',hv⟩ := mem_iUnion₂.mp ((h.stable t).ge u.property)
    exact ⟨i,hi',hv⟩
  choose p hp' hcov using cover
  let V := W ∪ range p
  have sub : V ⊆ D ∩ Ici t := union_subset hW (range_subset_iff.mpr hp')
  have size : #V ≤ #A := (mk_union_le _ _).trans
    ((add_le_add hs (mk_range_le.trans (mk_set_le C))).trans_eq (add_eq_self hA))
  refine ⟨V,sub,size,Subset.antisymm ?_ ?_,?_,?_⟩
  · rw [← h.stable t]
    exact iUnion₂_subset fun i h' => subset_iUnion₂_of_subset i (sub h') Subset.rfl
  · intro u hu
    exact mem_iUnion₂.mpr ⟨p ⟨u,hu⟩,Or.inr (mem_range_self _),hcov ⟨u,hu⟩⟩
  · exact (onSupport_image_local d reg V (small _)).mpr (hm.mono subset_union_left)
  · exact fun _ hs' => w.maximum.2 (OnSupport.mono hs' (image_subset_range _ _))


/-- There are θ successive small blocks in the actual ladder, and each one
covers the same original-coordinate trace and attains the outer maximum.
These blocks sit below the cut δ, but not necessarily below its earlier
regressive bound γ. -/
theorem FrechetTrace.successive_window_blocks {C : Set A} {D : Set (Point θ)} {F : Finset A}
    {d : Point θ → Point τ} {α γ δ : Point τ} {β : Point θ}
    {q : Point τ → ℕ → A} (h : FrechetTrace c (q ∘ d) η G C D F)
    (w : LadderWindow x d (#A) η α γ δ β)
    (hθ : θ.IsRegular) (hA : ℵ₀ ≤ #A) (hAθ : #A < θ)
    (hr : ∀ j, (c j).IsRegular) (hp : ∀ j, #A < c j)
    (ha : ∀ j, Possible c (x j)) (hi : ∀ j, θ < x j) :
    ∃ V : Point θ → Set (Point θ),
      (∀ i, V i ⊆ D ∧ #(V i) ≤ #A ∧ (⋃ k ∈ V i, range (q (d k))) = C ∧
        IsGreatest {ρ | OnSupport x (d '' V i) ρ} η) ∧
      ∀ ⦃i j⦄, i < j → ∀ u ∈ V i, ∀ v ∈ V j, d u < d v := by
  let P (V : Set (Point θ)) := V ⊆ D ∧ #V ≤ #A ∧
    (⋃ k ∈ V, range (q (d k))) = C ∧ IsGreatest {ρ | OnSupport x (d '' V) ρ} η
  have step (t : Point θ) : ∃ V ⊆ Ici t, #V < θ ∧ P V := by
    obtain ⟨V,hs,hn,hc,hm⟩ := h.localize_window w hθ hA hr hp ha hi t
    exact ⟨V,hs.trans inter_subset_right,hn.trans_lt hAθ,hs.trans inter_subset_left,hn,hc,hm⟩
  obtain ⟨m,V,_,hV,hl⟩ := separate_bounded_blocks hθ P step
  exact ⟨V,fun i => (hV i).2,fun {_ _} hij _ hu _ hv =>
    w.mono ((hl hij hu).trans_le ((hV _).1 hv))⟩

end InfinitaryCombinatorics.PCF
