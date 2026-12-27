import Formalizations.MeetingMAD.FiniteDetectorPrep

namespace Formalizations.MeetingMAD

open Set

theorem firstCell_in_union {u : ℕ → Set ℕ} {S : Set ℕ} {i : ℕ} (hi : i ∈ S) :
    firstCell u i ⊆ cellsUnion u S := fun x hx => Set.mem_iUnion₂.mpr ⟨i,hi,hx⟩

theorem firstCell_out_union {u : ℕ → Set ℕ} {S : Set ℕ} {i : ℕ} (hi : i ∉ S) :
    firstCell u i ⊆ (cellsUnion u S)ᶜ := by
  intro x hx h
  obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp h
  exact hi ((firstCell_unique hx hxj).symm ▸ hj)

theorem leastVertex_insert {e : Finset ℕ} {x : ℕ} (h : ∀ y ∈ e, x < y) :
    leastVertex (insert x e) = x := by
  have hne : (insert x e).Nonempty := ⟨x,Finset.mem_insert_self _ _⟩
  have hm := leastVertex_mem hne
  rcases Finset.mem_insert.mp hm with he | he
  · exact he
  · exact ((not_lt_of_ge (leastVertex_le (Finset.mem_insert_self x e))) (h _ he)).elim

/-- One last finite left-homogeneous block argument. Infinitely many
center indices whose cells lie in W force actual unbounded cliques
in the pullback of W, with no ultrafilter and no target injectivity
inside a physical packet. -/
theorem realized_color_positive {r : ℕ} {V : VertexBank} {f : ℕ → Finset ℕ → ℕ}
    {F : Set (Set ℕ)} (P : CenterPreparation r V f F)
    {u : ℕ → Set ℕ} {p q : ℕ → ℕ} (hp : StrictMono p) (hq : StrictMono q)
    {color : Finset ℕ → ℕ} {d : ℕ → ℕ}
    (hcolor : ∀ i (e : Finset ℕ), e.card = r → (∀ j ∈ e, i < j) →
      color (insert (q i) (e.map ⟨q,hq.injective⟩)) = d i)
    (hreal : ∀ t : Finset ℕ, t.card = r+1 →
      ∃ N, ∀ n ≥ N, f (P.rows (p n)) (t.image (P.center (p n))) ∈ firstCell u (color t))
    {I W : Set ℕ} (hI : I.Infinite)
    (hIW : ∀ i ∈ I, firstCell u (d i) ⊆ W) :
    Positive (fun n => cliqueRank (r+1) (V n)) (pullGraph f W) := by
  classical
  intro K N
  obtain ⟨B,hBI,hB⟩ := hI.exists_subset_card_eq (K+1)
  let qEmb : ℕ ↪ ℕ := ⟨q,hq.injective⟩
  have hEvent (t : Finset ℕ) : ∃ L, ∀ n ≥ L, t.card = r+1 →
      f (P.rows (p n)) ((t.map qEmb).image (P.center (p n))) ∈
        firstCell u (color (t.map qEmb)) := by
    by_cases h : t.card = r+1
    · obtain ⟨L,hL⟩ := hreal (t.map qEmb) (by simpa using h)
      exact ⟨L,fun n hn _ => hL n hn⟩
    · exact ⟨0,fun _ _ hc => (h hc).elim⟩
  choose L hL using hEvent
  let M := (B.map qEmb).sup id + 1
  let H := (B.powersetCard (r+1)).sup L
  let n := max N (max M H)
  let m := p n
  let a : ℕ → ℕ := fun i => P.center m (q i)
  have hq_lt (i : ℕ) (hi : i ∈ B) : q i < m := by
    have hm := Finset.le_sup (f := id) (Finset.mem_map.mpr ⟨i,hi,rfl⟩ :
      q i ∈ B.map qEmb)
    simp only [id_eq] at hm
    have hm' : M ≤ n := by dsimp [n]; omega
    exact lt_of_lt_of_le (show q i < n by dsimp [M] at hm'; omega) (show n ≤ m from hp.id_le n)
  have hAinj : Set.InjOn a (↑B : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact ((P.center_strict m _ _ (hq h) (hq_lt j hj)).ne he).elim
    · exact h
    · exact ((P.center_strict m _ _ (hq h) (hq_lt i hi)).ne he.symm).elim
  let C := B.image a
  have hCV : C ⊆ V (P.rows m) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact P.center_mem m (q i) (hq_lt i hi)
  have hCard : C.card = K+1 := (Finset.card_image_of_injOn hAinj).trans hB
  have hCl : Clique (r+1) (pullGraph f W (P.rows m)) C := by
    intro E hE hEc
    let t := B.filter (fun i => a i ∈ E)
    have htB : t ⊆ B := Finset.filter_subset _ _
    have hImage : t.image a = E := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hi).2
      · intro hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hE hx)
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hx⟩,rfl⟩
    have htCard : t.card = r+1 := by
      rw [← Finset.card_image_of_injOn (hAinj.mono (show (↑t : Set ℕ) ⊆ ↑B from htB)),hImage,hEc]
    have htne : t.Nonempty := Finset.card_pos.mp (by omega)
    let i := leastVertex t
    have hi : i ∈ t := leastVertex_mem htne
    have hie : (t.erase i).card = r := by
      have hc := Finset.card_erase_add_one hi
      omega
    have hcol : color (t.map qEmb) = d i := by
      have heq : insert (q i) ((t.erase i).map qEmb) = t.map qEmb := by
        change insert (qEmb i) ((t.erase i).map qEmb) = t.map qEmb
        rw [← Finset.map_insert,Finset.insert_erase hi]
      rw [← heq]
      exact hcolor i (t.erase i) hie (fun j hj =>
        lt_of_le_of_ne (leastVertex_le (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj).symm)
    have htP : t ∈ B.powersetCard (r+1) := Finset.mem_powersetCard.mpr ⟨htB,htCard⟩
    have hLn : L t ≤ n := le_trans (Finset.le_sup htP) (by dsimp [n,H]; omega)
    have hhit := hL t n hLn htCard
    have heq : (t.map qEmb).image (P.center m) = t.image a := by
      ext x
      constructor
      · intro hx
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy
        exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
      · intro hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨q i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,rfl⟩
    change f (P.rows m) ((t.map qEmb).image (P.center m)) ∈ _ at hhit
    rw [heq,hImage,hcol] at hhit
    exact hIW i (hBI (htB hi)) hhit
  refine ⟨P.rows m,?_ ,?_⟩
  · exact le_trans (le_max_left _ _) (le_trans (hp.id_le n) (P.row_strict.id_le m))
  · have hc := card_le_cliqueRank hCV hCl
    exact lt_of_lt_of_le (by rw [hCard]; omega) hc

/-- Final table plus the countable finite-range diagonal and left-homogeneous
Ramsey thinning yields one genuine positive opposite. -/
theorem centers_finish {r : ℕ} {V : VertexBank} {f : ℕ → Finset ℕ → ℕ}
    {F Spl : Set (Set ℕ)} (h : DetectorTables F Spl) (P : CenterPreparation r V f F) :
    ∃ W ∈ F, Positive (fun n => cliqueRank (r+1) (V n)) (pullGraph f W) := by
  classical
  obtain ⟨u,hu,hcover,houtputs⟩ := h.table P.guard P.guard_mem
  have ht (i : ℕ) : ∃ j, u j = P.guard i :=
    hcover (Set.mem_range_self i)
  choose pos hpos using ht
  let dec (m : ℕ) : Finset ℕ := (Encodable.decode (α := Finset ℕ) m).getD ∅
  have hdec (t : Finset ℕ) : dec (Encodable.encode t) = t := by simp [dec]
  let rawColor (i n : ℕ) : ℕ :=
    if (dec i).card = r+1 then firstIndex u (f (P.rows n) ((dec i).image (P.center n))) else 0
  let cap (i : ℕ) : ℕ := if (dec i).card = r+1 then pos (leastVertex (dec i)) else 0
  have hcap (i : ℕ) : ∃ N, ∀ n ≥ N, rawColor i n ≤ cap i := by
    by_cases hv : (dec i).card = r+1
    · refine ⟨(dec i).sup id+1,fun n hn => ?_⟩
      have he := P.edge_property n (dec i) hv (fun j hj => by
        have h := Finset.le_sup (f := id) hj
        simp only [id_eq] at h
        omega)
      rw [← hpos] at he
      simpa [rawColor,cap,hv] using (firstIndex_spec he).1
    · exact ⟨0,fun _ _ => by simp [rawColor,cap,hv]⟩
  obtain ⟨p,hp,a,ha,hstab⟩ := countable_stabilize rawColor cap hcap
  let c (t : Finset ℕ) := a (Encodable.encode t)
  have hreal (t : Finset ℕ) (htc : t.card = r+1) :
      ∃ N, ∀ n ≥ N, f (P.rows (p n)) (t.image (P.center (p n))) ∈ firstCell u (c t) := by
    refine ⟨max (Encodable.encode t) (t.sup id+1),fun n hn => ?_⟩
    have hvalid : ∀ i ∈ t, i < p n := by
      intro i hi
      have hs := Finset.le_sup (f := id) hi
      simp only [id_eq] at hs
      exact lt_of_lt_of_le (show i < n by omega) (show n ≤ p n from hp.id_le n)
    have he := P.edge_property (p n) t htc hvalid
    rw [← hpos] at he
    have hmem := (firstIndex_spec he).2
    have hc := hstab (Encodable.encode t) n (by omega)
    simp [rawColor,hdec,htc] at hc
    rw [hc] at hmem
    exact hmem
  have hcBound (t : Finset ℕ) (ht : t.card = r+1) : c t ≤ pos (leastVertex t) := by
    simpa [c,cap,hdec,ht] using ha (Encodable.encode t)
  have hLeft (x : ℕ) (e : Finset ℕ) (he : e.card = r) (hxe : ∀ y ∈ e, x < y) :
      c (insert x e) ≤ pos x := by
    have hx : x ∉ e := fun hh => (lt_irrefl x) (hxe x hh)
    have hc := hcBound (insert x e) (by rw [Finset.card_insert_of_notMem hx,he])
    rwa [leastVertex_insert hxe] at hc
  obtain ⟨q,hq,d,hd⟩ := left_homogeneous r c pos hLeft
  by_cases hRepeat : ∃ i, {j | d j = i}.Infinite
  · obtain ⟨i,hi⟩ := hRepeat
    exact ⟨u i,hu i,realized_color_positive P hp hq hd hreal hi
      (fun j hj => by rw [hj]; exact firstCell_subset u i)⟩
  · have hRange : (Set.range d).Infinite := by
      intro hf
      have hfin (i : ℕ) : {j | d j = i}.Finite :=
        Set.not_infinite.mp (fun h => hRepeat ⟨i,h⟩)
      apply (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
      exact (hf.biUnion (fun i _ => hfin i)).subset (fun j _ => Set.mem_iUnion₂.mpr
        ⟨d j,Set.mem_range_self j,rfl⟩)
    obtain ⟨S,hS,hSplit⟩ := h.splitting (Set.range d) hRange
    have hI₁ : {i | d i ∈ S}.Infinite := by
      intro hf
      exact hSplit.1 ((hf.image d).subset (by rintro x ⟨⟨i,rfl⟩,hi⟩; exact ⟨i,hi,rfl⟩))
    have hI₂ : {i | d i ∉ S}.Infinite := by
      intro hf
      exact hSplit.2 ((hf.image d).subset (by rintro x ⟨⟨i,rfl⟩,hi⟩; exact ⟨i,hi,rfl⟩))
    obtain ⟨W,hW,hsides⟩ := houtputs S hS
    refine ⟨W,hW,?_⟩
    rcases hsides with hs | hs
    · exact realized_color_positive P hp hq hd hreal hI₁
        (fun i hi => (firstCell_in_union (u := u) (show d i ∈ S from hi)).trans hs)
    · exact realized_color_positive P hp hq hd hreal hI₂
        (fun i hi => (firstCell_out_union (u := u) (show d i ∉ S from hi)).trans hs)

/-- All finite-arity full-branch detectors, derived only from ordinary
splitters and real countable inclusion tables of earlier opposite cuts.
No arbitrary infinitely-colored Ramsey principle is assumed. -/
theorem finite_full_detector {F Spl : Set (Set ℕ)} (h : DetectorTables F Spl)
    (r : ℕ) : DetectorConclusion F r := by
  induction r with
  | zero => exact detector_zero h
  | succ r ih =>
    intro V hg f hsep
    obtain ⟨P⟩ := prepare_centers ih hg hsep
    exact centers_finish h P

end Formalizations.MeetingMAD