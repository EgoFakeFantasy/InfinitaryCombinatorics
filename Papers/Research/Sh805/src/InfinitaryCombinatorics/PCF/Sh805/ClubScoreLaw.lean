import InfinitaryCombinatorics.PCF.Sh805.ClubScoreTransfer

/-!
# A joint original readout for all the fixed rows of any extending outer ultrafilter
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

theorem ClubScoreTower.source (w : ClubScoreTower k E P s W) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hU : U.IsUltrafilterDual)
    (he : (w.join hd h.uncountable).Le U) :
    ∃ V f, GlobalScoreLaw k E V f ∧
      ∀ n, HasTrueCofinality (frame (s n) U) (length (f n)) := by
  choose f _hf ht using fun n => (w.scores n).realize hU
  obtain ⟨V,hV⟩ := global_score_law (E := E) (f := f) h hd fun n _ hD =>
    w.test h hd hU (Ideal.le_trans (w.stage hd h.uncountable n) he) (fun m _ => ht m) hD
  exact ⟨V,f,hV,ht⟩

theorem ClubScoreTower.same (w : ClubScoreTower k E P s W) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hU : U.IsUltrafilterDual)
    (he : (w.join hd h.uncountable).Le U) :
    ∃ V : Ideal (Point δ), V.IsUltrafilterDual ∧ V.Eventually (· ∈ E) ∧
      (∀ D : Set (Point δ), IsClub D → V.Eventually (· ∈ D)) ∧
      ∀ n (τ : Cardinal.{u}), HasTrueCofinality (frame (s n) U) (length τ) ↔
        HasTrueCofinality (frame (horizontalRow k n) V) (length τ) := by
  obtain ⟨V,f,hV,ht⟩ := w.source h hd hU he
  exact ⟨V,hV.ultra,hV.source,hV.clubs,fun n _ =>
    ⟨fun hr => unique_tcf _ (ht n) hr ▸ hV.actual n,
      fun hr => unique_tcf _ (hV.actual n) hr ▸ ht n⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# All fixed finite rows on a club-extending law have the true global upper bound
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

theorem GlobalScoreLaw.upper (v : GlobalScoreLaw k E V f) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hm : μ.IsSingular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (n : ℕ) : f (n+1) ≤ finStep μ (n+1) := by
  let A := horizontalRow k (n+1)
  have hr := (h.reading (n+1)).regular
  have hp := (h.reading (n+1)).prog
  have hl := h.large
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  let Q := {j | ∃ m ≤ n, j ∈ B (finStep μ (m+1))}
  have hlt : δ < μ := by
    let i := (point_nonempty hd).some
    exact (hl i).trans (h.below i)
  have ha (j) : δ < A j := (hl j).trans (lt_finStep_succ _ _)
  have ht (ξ) (hξ : ξ < μ) : (pointNS hd h.uncountable).Eventually fun i => ξ < A i := by
    obtain ⟨i,hi⟩ := he _ hξ
    apply (pointNS_normal hd h.uncountable).2 {i | ¬ ξ < A i}
    exact ⟨_,PcfProject.isClub_Ici i,fun j hj hn =>
      hn ((hi.trans_le (h.strict.monotone hj)).trans (lt_finStep_succ _ _))⟩
  obtain ⟨D,hD,hq⟩ := finStep_club_cover (n := n+1) (W := Q) hd h.uncountable hlt hm
    h.below h.continuous hr hp id ha (fun i => finStep_lt (h.below i) hm _)
    ht ((pointNS hd h.uncountable).eventually_of_forall fun _ => le_rfl)
    (fun j => ⟨_,hB.generates _,fun _ hj => ⟨j.val,Nat.le_of_lt_succ j.isLt,hj⟩⟩)
  by_contra! hno
  have hu := (hB.readout_iff hr hp hp v.ultra.1 id).mp (v.actual (n+1))
  let P₀ (m : ℕ) (j : Point δ) := m ≤ n → j ∉ B (finStep μ (m+1))
  have hw (m : ℕ) : V.Eventually (P₀ m) := by
    by_cases hm : m ≤ n
    · exact V.eventually_mono (hu.2 _ (((finStep_strictMono μ).monotone
        (Nat.succ_le_succ hm)).trans_lt hno)) fun _ h' _ => h'
    exact V.eventually_of_forall fun _ h' => (hm h').elim
  apply v.ultra.1.not_eventually_of_forall_not _ (V.eventually_and (v.clubs D hD)
    (owner_eventually_below hw n))
  rintro j ⟨h₁,h₂⟩
  obtain ⟨m,hm,hh⟩ := hq j h₁
  exact h₂ m hm hm hh

end InfinitaryCombinatorics.PCF

/-!
# The simultaneous source readings lie strictly above the singular limit
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

theorem GlobalScoreLaw.above (v : GlobalScoreLaw k E V f) (h : CutRowData k μ G C)
    (hm : μ.IsSingular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (n : ℕ) : μ < f n := by
  have hr := (h.reading n).regular
  have ht := true_length_regular hr v.ultra.1 (v.actual n)
  refine lt_of_le_of_ne (le_of_not_gt ?_) (fun h' => hm.not_isRegular (h'.symm ▸ ht))
  intro hn
  obtain ⟨j,hj⟩ := he _ hn
  have hs : OnSupport (horizontalRow k n) (Ici j) (f n) :=
    ⟨V,v.ultra,fun hh => (v.ultra.small_iff_not_eventually _).mp hh
      (v.clubs (Ici j) (PcfProject.isClub_Ici j)),v.actual n⟩
  obtain ⟨l,hl,hle⟩ := hs.lower hr
  have hx : k l < horizontalRow k n l := by
    cases n with
    | zero => exact (lt_omegaStep _).trans (Order.lt_succ _)
    | succ m => exact lt_finStep_succ _ _
  exact hle.not_gt ((hj.trans_le (h.strict.monotone hl)).trans hx)

theorem GlobalScoreLaw.finite (v : GlobalScoreLaw k E V f) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hm : μ.IsSingular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (n : ℕ) : ∃ m ≤ n, f (n+1) = finStep μ (m+1) := by
  obtain ⟨m,hr⟩ := mem_finStep_interval (v.above h hm he (n+1)) (v.upper h hd hm he n)
  exact ⟨m.val,Nat.le_of_lt_succ m.isLt,hr⟩

end InfinitaryCombinatorics.PCF

/-!
# The same normal stage forces high local scores, before any outer ultrafilter
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

theorem ClubScoreTower.high
    (w : ClubScoreTower k E (HighContact k E a) s W)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (n : ℕ) :
    (pressureIdeal (W (n+1)) hd h.uncountable).Eventually fun i =>
      Order.cof (Iio i) = ℵ₀ ∧ omegaStep (omegaStep (k i)) < s 0 i ∧
      ∀ m < n, a ≤ m → finStep (omegaStep (k i)) (m+1) ≤ s (m+1) i ∧
        s (m+1) i ≤ s 0 i := by
  refine Ideal.eventually_mono _ (pressureIdeal.stress (W (n+1)) hd h.uncountable
    (IsClub.univ : IsClub (univ : Set (Point δ)))) ?_
  rintro i ⟨_,V,hV,_⟩
  have hp := w.nested (Nat.zero_le (n+1)) i hV
  rw [w.zero] at hp
  obtain ⟨_,hc,τ,ht,hh,he⟩ := hp
  have hz := unique_tcf _ ht (w.reads 0 i V (w.nested (Nat.succ_le_succ (Nat.zero_le n)) i hV))
  refine ⟨hc,hh.trans_eq hz,?_⟩
  intro m hm ha
  obtain ⟨ν,hν,hv,hn⟩ := he m ha
  have hm' : m+1+1 ≤ n+1 := Nat.succ_le_succ hm
  have hr := unique_tcf _ hv (w.reads (m+1) i V (w.nested hm' i hV))
  exact ⟨hn.trans_eq hr,hr.symm.trans_le (hν.trans_eq hz)⟩

theorem ClubScoreTower.transfer_bound
    (w : ClubScoreTower k E P s W) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hm : μ.IsSingular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hU : U.IsUltrafilterDual) (hj : (w.join hd h.uncountable).Le U) :
    ∃ V f, GlobalScoreLaw k E V f ∧
      (∀ n, HasTrueCofinality (frame (s n) U) (length (f n))) ∧
      μ < f 0 ∧ ∀ n, ∃ m ≤ n, f (n+1) = finStep μ (m+1) := by
  obtain ⟨V,f,v,ht⟩ := w.source h hd hU hj
  exact ⟨V,f,v,ht,v.above h hm he 0,v.finite h hd hm he⟩

end InfinitaryCombinatorics.PCF

/-!
# At a fixed finite stage no further strengthening of the outer ideal is needed
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

theorem ClubScoreTower.finite_source (w : ClubScoreTower k E P s W)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hU : U.IsUltrafilterDual) (he : (pressureIdeal (W n) hd h.uncountable).Le U) :
    ∃ V f, GlobalScoreLaw k E V f ∧
      ∀ m < n, HasTrueCofinality (frame (s m) U) (length (f m)) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  choose y _hy hy using fun m => (w.scores m).realize hU
  let A := {D : Set (Point δ) // IsClub D}
  let B (D : A) := ClubScoreTest k E y n D.val
  let d₀ : A := ⟨univ,IsClub.univ⟩
  have hv (D : A) : ∃ V ∈ B D, V.IsUltrafilterDual := by
    obtain ⟨V,hV⟩ := w.test h hd hU he (f := y) (fun m _ => hy m) D.property
    exact ⟨V,hV,hV.1⟩
  have hg (D F : A) : ∃ t, B t ⊆ B D ∧ B t ⊆ B F :=
    ⟨⟨_,D.property.inter hco F.property⟩,
      ClubScoreTest.mono le_rfl inter_subset_left,ClubScoreTest.mono le_rfl inter_subset_right⟩
  obtain ⟨V,hV⟩ := law_cluster_of_directed ⟨d₀⟩ hv hg
  choose f _hf hf using fun m => (h.reading m).realize (hV d₀).ultra
  refine ⟨V,f,⟨(hV d₀).ultra,?_,?_,hf⟩,?_⟩
  · exact (hV d₀).retain fun L hl => L.eventually_mono hl.2.1 fun _ hi => hi.1
  · intro D hD
    exact (hV ⟨D,hD⟩).retain fun L hl => L.eventually_mono hl.2.1 fun _ hi => hi.2
  intro m hm
  have hr := (h.reading m).closed (τ := y m) (hV d₀) (fun _ hl => hl.1)
    (fun _ hl => hl.2.2 m hm)
  exact unique_tcf _ hr (hf m) ▸ hy m

end InfinitaryCombinatorics.PCF

/-!
# The finite ordinal window holds for every extension of this very normal stage
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

theorem ClubScoreTower.finite_band (w : ClubScoreTower k E P s W)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hm : μ.IsSingular)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hU : U.IsUltrafilterDual) (hj : (pressureIdeal (W (n+1)) hd h.uncountable).Le U) :
    ∃ V f, GlobalScoreLaw k E V f ∧
      (∀ m ≤ n, HasTrueCofinality (frame (s m) U) (length (f m))) ∧
      μ < f 0 ∧ ∀ m < n, ∃ r ≤ m, f (m+1) = finStep μ (r+1) := by
  obtain ⟨V,f,hV,hf⟩ := w.finite_source h hd hU hj
  exact ⟨V,f,hV,fun m hm => hf m (Nat.lt_succ_of_le hm),hV.above h hm he 0,
    fun m _ => hV.finite h hd hm he m⟩

end InfinitaryCombinatorics.PCF

/-!
# At the first positive stage all extending outer ultrafilters give the true successor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

theorem ClubScoreTower.first_true (w : ClubScoreTower k E P s W)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hm : μ.IsSingular)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) :
    HasTrueCofinality (frame (s 1) (pressureIdeal (W 2) hd h.uncountable))
      (length (Order.succ μ)) := by
  have hr := (w.scores 1).regular
  apply tcf_of_all_extensions hr (w.scores 1).prog
    ((w.pressure 2).proper hd h.uncountable)
  intro U hU hle
  obtain ⟨V,f,_,hf,_,hh⟩ := w.finite_band h hd hm he (n := 1) hU hle
  obtain ⟨r,hr,heq⟩ := hh 0 (by decide)
  have hx : f 1 = Order.succ μ := by
    have h₀ : r = 0 := Nat.eq_zero_of_le_zero hr
    subst r
    exact heq
  exact hx ▸ hf 1 le_rfl

end InfinitaryCombinatorics.PCF

/-!
# Sh:805 obstruction: a fixed score table before the club restrictions and the outer law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

/-- Finite stages carry genuine simultaneous cut laws above every
individual club. Every ultrafilter over their union has a single original
global marginal with the same readings on all fixed rows, even though
the finite stages need not have a common positive set of cut indices. -/
theorem FiniteRowClub.pressure_tower (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C E G d a s W, E ⊆ S ∧ CutRowData k μ G C ∧ TracePlateau k μ G E d ∧ d ≤ a ∧
      ClubScoreTower k E (HighContact k E a) s W := by
  obtain ⟨C,E,G,d,a,hE,h,q,ha,hp⟩ := hf.high_pressure hm hd hu hk hb hg hc he hw hbad hS
  obtain ⟨s,W,ht⟩ := hp.tower h hd
  exact ⟨C,E,G,d,a,s,W,hE,h,q,ha,ht⟩

end InfinitaryCombinatorics.PCF
