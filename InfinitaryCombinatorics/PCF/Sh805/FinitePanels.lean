import InfinitaryCombinatorics.PCF.Sh805.HatWindows

/-!
# A finite-window criterion on the retained source

The window is chosen for the specified cut and tail. Nothing here proves that such windows always exist.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section CutPanelTail

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {H : Point δ → ℕ → Point δ → Prop}
  {R : Set (Point δ)} {l : Point δ} {s : Point δ → Point δ}

def cutPanel (E : Set (Point δ)) (H : Point δ → ℕ → Point δ → Prop)
    (a b : ℕ) (i : Point δ) : Set (Point δ) :=
  {j | j ∈ E ∧ j < i ∧ ∀ n ≥ a, n ≤ b → H i n j}

theorem cutPanel_mono (hab : a ≤ b) :
    cutPanel E H n b i ⊆ cutPanel E H n a i :=
  fun _ hj => ⟨hj.1,hj.2.1,fun _ hr hs => hj.2.2 _ hr (hs.trans hab)⟩

def panelSites (E : Set (Point δ)) (H : Point δ → ℕ → Point δ → Prop)
    (a b : ℕ) (T : Set (Point δ)) : Set (Point δ) :=
  {i | (∃ l, l < i) ∧ ∀ l < i, ∃ j ∈ T, j ∈ cutPanel E H a b i ∧ l < j}

theorem CutLaw.panel (w : CutLaw E i U)
    (h : ∀ n ≥ a, U.Eventually (H i n)) (b : ℕ) :
    U.Eventually (· ∈ (cutPanel E H a b i)) := by
  induction b with
  | zero =>
    by_cases ha : a ≤ 0
    · refine U.eventually_mono (U.eventually_and w.sites (h 0 ha)) ?_
      intro j hj
      exact ⟨hj.1.1,hj.1.2,fun n _ hn => (Nat.eq_zero_of_le_zero hn).symm ▸ hj.2⟩
    exact U.eventually_mono w.sites fun _ hj =>
      ⟨hj.1,hj.2,fun _ hn hn' => (ha (hn.trans hn')).elim⟩
  | succ b ih =>
    by_cases ha : a ≤ b+1
    · refine U.eventually_mono (U.eventually_and ih (h _ ha)) ?_
      intro j hj
      refine ⟨hj.1.1,hj.1.2.1,?_⟩
      intro n hn hn'
      rcases hn'.eq_or_lt with rfl|hl
      · exact hj.2
      exact hj.1.2.2 n hn (Nat.le_of_lt_succ hl)
    exact U.eventually_mono w.sites fun _ hj =>
      ⟨hj.1,hj.2,fun _ hn hn' => (ha (hn.trans hn')).elim⟩

theorem CutLaw.panel_site (w : CutLaw E i U) (ht : U.Eventually (· ∈ T))
    (h : ∀ n ≥ a, U.Eventually (H i n)) (b : ℕ) : i ∈ panelSites E H a b T := by
  constructor
  · by_contra hn
    exact w.ultra.1.not_eventually_of_forall_not (fun j hj => hn ⟨j,hj.2⟩) w.sites
  intro l hl
  by_contra hn
  exact w.ultra.1.not_eventually_of_forall_not
    (fun j hj => hn ⟨j,hj.1,hj.2.1,hj.2.2⟩)
    (U.eventually_and ht (U.eventually_and (w.panel h b) (w.finalSeg _ hl)))

end CutPanelTail

section CutPanelFilter

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {H : Point δ → ℕ → Point δ → Prop}
  {R : Set (Point δ)} {l : Point δ} {s : Point δ → Point δ}

def cutPanelIdeal (E : Set (Point δ)) (H : Point δ → ℕ → Point δ → Prop)
    (a : ℕ) (T : Set (Point δ)) (i : Point δ) (hi : ∃ l, l < i) : Ideal (Point δ) where
  Small A := ∃ b, ∃ l < i, ∀ j ∈ T, j ∈ cutPanel E H a b i → l < j → ¬ A j
  empty_small := ⟨0,hi.choose,hi.choose_spec,fun _ _ _ _ hh => hh⟩
  subset_small := by
    rintro _ _ ⟨b,l,hl,h⟩ hs
    exact ⟨b,l,hl,fun j hj hp ht hh => h j hj hp ht (hs j hh)⟩
  union_small := by
    rintro _ _ ⟨b,l,hl,h⟩ ⟨c,t,ht,h'⟩
    refine ⟨max b c,max l t,max_lt hl ht,?_⟩
    rintro j hj hp he (hA|hB)
    · exact h _ hj (cutPanel_mono (le_max_left _ _) hp) ((le_max_left _ _).trans_lt he) hA
    exact h' _ hj (cutPanel_mono (le_max_right _ _) hp) ((le_max_right _ _).trans_lt he) hB

theorem panelSites_iff :
    (∀ b, i ∈ panelSites E H a b T) ↔
      ∃ U, CutLaw E i U ∧ U.Eventually (· ∈ T) ∧ ∀ n ≥ a, U.Eventually (H i n) := by
  refine ⟨?_,fun ⟨_,w,ht,h⟩ b => w.panel_site ht h b⟩
  intro h
  have hi := (h 0).1
  let L := cutPanelIdeal E H a T i hi
  have hl : L.IsProper := by
    rintro ⟨b,l,hl,hn⟩
    obtain ⟨j,hj,hp,he⟩ := (h b).2 l hl
    exact hn j hj hp he trivial
  obtain ⟨U,hU,hu⟩ := exists_ultrafilterDual_ideal_extending _ hl
  refine ⟨U,⟨hU,hu _ ⟨0,hi.choose,hi.choose_spec,fun _ _ hj _ hn => hn ⟨hj.1,hj.2.1⟩⟩,
    fun t ht => hu _ ⟨0,t,ht,fun _ _ _ he hn => hn he⟩⟩,
    hu _ ⟨0,hi.choose,hi.choose_spec,fun _ hj _ _ hn => hn hj⟩,?_⟩
  exact fun n hn => hu _ ⟨n,hi.choose,hi.choose_spec,fun _ _ hj _ hh => hh (hj.2.2 _ hn le_rfl)⟩

end CutPanelFilter

section CompletePanelSites

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {H : Point δ → ℕ → Point δ → Prop}
  {R : Set (Point δ)} {l : Point δ} {s : Point δ → Point δ}

def missesHats (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (i : Point δ) (n : ℕ) (j : Point δ) : Prop :=
  (j,n+1) ∉ cutHats k G i

def panelFront (E : Set (Point δ)) (H : Point δ → ℕ → Point δ → Prop)
    (a : ℕ) (T : Set (Point δ)) : Set (Point δ) :=
  {i | Order.cof (Iio i) = ℵ₀ ∧ ∀ b, i ∈ panelSites E H a b T}

theorem CutRowData.contact_sites (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (ha : d ≤ a) (hp : 0 < a)
    (T : Set (Point δ)) :
    clubSites (HighContact k E a) T = panelFront E (missesHats k G) a T := by
  ext i
  change (∃ U, (CutLaw E i U ∧ Order.cof (Iio i) = ℵ₀ ∧
    ∃ τ, FullRowsOn k U i a τ) ∧ U.Eventually (· ∈ T)) ↔
      Order.cof (Iio i) = ℵ₀ ∧ ∀ b, i ∈ panelSites E (missesHats k G) a b T
  rw [panelSites_iff]
  constructor
  · rintro ⟨U,⟨w,hi,hs⟩,ht⟩
    exact ⟨hi,U,w,ht,(h.full_iff q hd ha hp w).mp hs⟩
  rintro ⟨hi,U,w,ht,hs⟩
  exact ⟨U,⟨w,hi,(h.full_iff q hd ha hp w).mpr hs⟩,ht⟩

end CompletePanelSites

section PanelCoupling

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}

theorem CutRowData.panel_front_stationary (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (ha : d ≤ a) (hp : 0 < a)
    (w : ClubReservoir E (HighContact k E a))
    (he : T ⊆ E) (ht : PcfProject.Stationary T) :
    PcfProject.Stationary (panelFront E (missesHats k G) a T) := by
  rw [← h.contact_sites q hd ha hp]
  exact w.full T he ht

end PanelCoupling

section CutContactSupply

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}

theorem ClubReservoir.raise_contact (w : ClubReservoir E (HighContact k E a))
    (q : TracePlateau k μ G E d) (h : CutRowData k μ G C)
    (ha : a ≤ b) (hb : d ≤ b) :
    ClubReservoir E (HighContact k E b) := by
  have hs (T : Set (Point δ)) :
      clubSites (HighContact k E a) T ⊆ clubSites (HighContact k E b) T := by
    rintro i ⟨U,hU,ht⟩
    exact ⟨U,HighContact.mono ha hU,ht⟩
  exact ⟨⟨fun _ _ hh => hh.1,fun _ _ hc => q.contact_cluster h hb hc,
    fun _ ht => stationary_mono (hs _) (w.many _ ht)⟩,
    fun _ hT hl => stationary_mono (hs _) (w.full _ hT hl)⟩

theorem FiniteRowClub.panel_reservoir (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ C E G d a, E ⊆ S ∧ CutRowData k μ G C ∧ TracePlateau k μ G E d ∧
      d ≤ a ∧ 0 < a ∧ ClubReservoir E (HighContact k E a) ∧
      ∀ b ≥ a, ∀ T ⊆ E, PcfProject.Stationary T →
        PcfProject.Stationary (panelFront E (missesHats k G) b T) := by
  obtain ⟨C,E,G,d,a,hs,h,q,ha,w⟩ := hf.reservoir hm hd hu hk hb hg hc he hw hbad hS
  have h' : d ≤ a+1 := ha.trans (Nat.le_succ _)
  refine ⟨C,E,G,d,a+1,hs,h,q,h',Nat.succ_pos _,w.raise_contact q h (Nat.le_succ _) h',?_⟩
  intro b hb T ht hT
  exact h.panel_front_stationary q hd (h'.trans hb) (Nat.succ_pos _ |>.trans_le hb)
    (w.raise_contact q h ((Nat.le_succ _).trans hb) (h'.trans hb)) ht hT

end CutContactSupply

section CutPanelCap

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}

/-- Each listed subset of the original array has all its possible values
bounded by the cut terminal. The lists can change from row to row. -/
def LowArrayCap (k : Point δ → Cardinal.{u}) (i : Point δ)
    (B : Set (Point δ × ℕ)) : Prop :=
  ∀ τ, OnSupport (rowArray k) B τ → τ ≤ horizontalRow k 0 i

theorem LowArrayCap.reject {B : Set (Point δ × ℕ)} (z : LowArrayCap k i B)
    (h : CutRowData k μ G C) (w : CutLaw E i U) (v : FullRowsOn k U i a τ)
    (ha : a ≤ n) (hn : 0 < n) :
    U.Eventually fun j => (j,n+1) ∉ B := by
  obtain ⟨ν,_,ht,hl⟩ := v.2.2 n ha
  let D := U.pushforward (fun j => (j,n+1))
  have hv := w.ultra.pushforward (fun j => (j,n+1))
  have ht' := (readout_tcf_iff (fun j => (j,n+1)) (rowArray_regular h.aleph)
    (fun t => (h.size t.1).trans (base_lt_horizontalRow k t.2 t.1)) w.ultra _).mpr ht
  have hh : horizontalRow k 0 i < finStep (omegaStep (k i)) (n+1) :=
    finStep_strictMono _ (Nat.succ_lt_succ hn)
  have hs : D.Small (· ∈ B) := by
    by_contra hh'
    exact (hh.trans_le hl).not_ge (z ν ⟨D,hv,hh',ht'⟩)
  exact D.subset_small hs (fun _ hx => not_not.mp hx)

end CutPanelCap

section CutPanelFailure

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}

def PanelCover (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (i : Point δ) (a : ℕ) : Prop :=
  ∃ b, ∃ l < i, ∃ B, LowArrayCap k i B ∧
    ∀ j ∈ E, l < j → j < i → ∃ n ≥ a, n ≤ b ∧ (j,n+1) ∈ B

theorem FullRowsOn.no_panel (v : FullRowsOn k U i a τ)
    (h : CutRowData k μ G C) (w : CutLaw E i U) (ha : 0 < a) :
    ¬ PanelCover k E i a := by
  rintro ⟨b,l,hl,B,hB,hcov⟩
  have hz : ∀ n ≥ a, U.Eventually (fun j => (j,n+1) ∉ B) :=
    fun n hn => hB.reject h w v hn (ha.trans_le hn)
  have hp := w.panel (H := fun _ n j => (j,n+1) ∉ B) hz b
  apply w.ultra.1.not_eventually_of_forall_not _ (U.eventually_and hp (w.finalSeg _ hl))
  intro j hj
  obtain ⟨n,hn,hn',hh⟩ := hcov j hj.1.1 hj.2 hj.1.2.1
  exact hj.1.2.2 n hn hn' hh

theorem FiniteRowClub.omega_of_panel_cover (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hS : PcfProject.Stationary S) (hD : IsClub D)
    (hcov : ∀ i ∈ D, Order.cof (Iio i) = ℵ₀ → i ∈ StrictLimitPoints S →
      ∀ a, 0 < a → PanelCover k S i a) :
    OmegaOneClub k μ := by
  by_contra hn
  obtain ⟨C,E,G,d,a,hE,h,_,_,ha,w,_⟩ := hf.panel_reservoir hm hd hu hk hb hg hc he hw hn hS
  obtain ⟨i,⟨U,⟨u,hi,τ,v⟩,_⟩,hD'⟩ := w.many D hD _ hD
  exact v.no_panel h (u.enlarge hE) ha
    (hcov i hD' hi (u.enlarge hE).strict_limit a ha)

end CutPanelFailure

end InfinitaryCombinatorics.PCF
