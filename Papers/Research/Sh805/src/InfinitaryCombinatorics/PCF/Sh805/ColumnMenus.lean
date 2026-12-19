import InfinitaryCombinatorics.PCF.RowCut
import InfinitaryCombinatorics.PCF.Sh805.ColumnFloors

/-!
# Separating opposite terminal columns from spectra of actual menus
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section TerminalColumnCap

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

def columnMenu (E : Set (Point δ)) (d : ℕ) : Set (Point δ × ℕ) :=
  {x | x.1 ∈ E ∧ (x.2 = 0 ∨ d < x.2)}

theorem NestedTrace.whole_cap (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (hi : i ∈ E) (hs : S ⊆ E ∩ Iio i) (ha : d ≤ a) :
    columnMenu S a ⊆ G (horizontalRow k 0 i) := by
  rintro ⟨j,_|n⟩ ⟨hj,hl⟩
  · exact w.nested _ hi _ (hs hj).1 (hs hj).2
  exact h.system.transitive _ _ (w.nested _ hi _ (hs hj).1 (hs hj).2)
    (w.tail _ (hs hj).1 n (ha.trans (Nat.le_of_lt_succ (hl.resolve_left (Nat.succ_ne_zero n)))))

theorem NestedTrace.whole_upper (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (hi : i ∈ E) (hs : S ⊆ E ∩ Iio i) (ha : d ≤ a)
    (hv : OnSupport (rowArray k) (columnMenu S a) ν) : ν ≤ horizontalRow k 0 i :=
  Order.lt_succ_iff.mp ((below_iff_onSupport (rowArray_regular h.aleph)).mp
    (h.system.generates _).small _ (hv.mono (w.whole_cap h hi hs ha)))

end TerminalColumnCap

section NestedColumnSeparation

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TerminalColumnPair.omitted (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) :
    ∃ l ∈ E, ∀ i ∈ T, (l,0) ∉ G (horizontalRow k 0 i) := by
  classical
  let _ := point_nonempty hd
  let _ := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  by_contra! hn
  have aux (j : Point δ) : ∃ t, j ∈ E → t ∈ T ∧ (j,0) ∈ G (horizontalRow k 0 t) := by
    by_cases hj : j ∈ E
    · obtain ⟨t,ht,hh⟩ := hn j hj
      exact ⟨t,fun _ => ⟨ht,hh⟩⟩
    exact ⟨j,fun hh => (hj hh).elim⟩
  choose t ht using aux
  obtain ⟨F,hF,hf⟩ := club_closed_below hd h.uncountable t
  obtain ⟨i,hi,hD,hiF⟩ := z.right.stationary _ (z.club.inter hco hF)
  obtain ⟨W,x⟩ := z.left_read
  have u := x.active i (z.limits hD).1
  have he := terminal_le_of_mem h.aleph h.size h.system u.ultra (x.reads i)
    ((W i).eventually_mono u.sites fun j hj =>
      h.system.transitive _ _ (z.right.nested i hi (t j) (ht _ hj.1).1 (hf i hiF j hj.2))
        (ht _ hj.1).2)
  exact (z.exact h ⟨hi,hD⟩).2.1.not_ge (he.trans (Order.succ_le_of_lt (lt_omegaStep _)))

theorem TerminalColumnPair.omitted_tail (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) :
    ∃ l, ∀ j ∈ E, l < j → ∀ i ∈ T, (j,0) ∉ G (horizontalRow k 0 i) := by
  obtain ⟨l,hl,ho⟩ := z.omitted h hd
  exact ⟨l,fun j hj hlj i hi hv =>
    ho i hi (h.system.transitive _ _ hv (z.left.nested j hj l hl hlj))⟩

end NestedColumnSeparation

section ColumnUniformCutoff

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem NestedTrace.uniform_avoid (r : NestedTrace k μ G T b)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (ho : ∀ i ∈ T, (j,0) ∉ G (horizontalRow k 0 i)) :
    ∃ a : ℕ, ∀ n ≥ a, ∀ i ∈ T, (j,n+1) ∉ G (horizontalRow k 0 i) := by
  classical
  let _ := point_nonempty hd
  let _ := Cardinal.noMaxOrder hd.aleph0_le
  by_contra! hn
  choose m hm t ht hh using hn
  choose s hs using fun n => exists_gt (t n)
  obtain ⟨i,hi,hl⟩ := r.stationary _ (cut_countable_club hd h.uncountable
    (A := fun n => Ici (s n)) fun _ => PcfProject.isClub_Ici _)
  obtain ⟨N,hN⟩ := missing_pure_tail h.aleph h.vertical h.system (ho i hi)
  have hti := (hs N).trans_le (show s N ≤ i from mem_iInter.mp hl N)
  exact hN _ (hm N) (h.system.transitive _ _
    (r.nested i hi (t N) (ht N) hti) (hh N))

def MissesColumn (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (S T : Set (Point δ)) (a : ℕ) : Prop :=
  ∀ i ∈ T, ∀ x ∈ columnMenu S a, x ∉ G (horizontalRow k 0 i)

end ColumnUniformCutoff

section ColumnUniformSource

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TerminalColumnPair.uniform (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hs : S ⊆ E) (hS : PcfProject.Stationary S) (N : ℕ) :
    ∃ A ⊆ S, PcfProject.Stationary A ∧ ∃ a ≥ N, MissesColumn k G A T a := by
  let _ := point_nonempty hd
  let _ := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  obtain ⟨l,hl⟩ := z.omitted_tail h hd
  obtain ⟨t,ht⟩ := exists_gt l
  have hR := stationary_inter_isClub hco hS (PcfProject.isClub_Ici t)
  have ho (j) (hj : j ∈ S ∩ Ici t) := hl _ (hs hj.1) (ht.trans_le hj.2)
  obtain ⟨n,A,hA,ha,h'⟩ := station_constant_nat hd h.uncountable hR
    (fun j n => ∀ m ≥ n, ∀ i ∈ T, (j,m+1) ∉ G (horizontalRow k 0 i))
    (fun j hj => z.right.uniform_avoid h hd (ho j hj))
  refine ⟨A,hA.trans inter_subset_left,ha,max n N,le_max_right _ _,?_⟩
  rintro i hi ⟨j,_|m⟩ ⟨hj,hm⟩
  · exact ho j (hA hj) i hi
  exact h' j hj m ((le_max_left _ _).trans (Nat.le_of_lt_succ
    (hm.resolve_left (Nat.succ_ne_zero _)))) i hi

theorem MissesColumn.spectral (v : MissesColumn k G S T a)
    (h : CutRowData k μ G C) (hi : i ∈ T) (ht : OnSupport (rowArray k) (columnMenu S a) τ)
    {x : Point δ × ℕ} (hx : x ∈ G (horizontalRow k 0 i)) : rowArray k x ≠ τ := by
  rintro rfl
  obtain ⟨U,hu,hs,ht'⟩ := ht
  have hp := rowArray_progressive h.aleph h.size
  have he := ((h.system.readout_iff (rowArray_regular h.aleph) hp hp hu.1 id).mp ht').1
  apply hs
  apply U.subset_small he
  intro y hy hy'
  exact v _ hi _ hy (h.system.transitive _ _ hx hy')

end ColumnUniformSource

section ColumnMenuSpectrum

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem CutRowData.menu_row (h : CutRowData k μ G C)
    (hn : a ≤ n) (ht : OnSupport (horizontalRow k (n+1)) S τ) :
    OnSupport (rowArray k) (columnMenu S a) τ := by
  obtain ⟨U,hu,hs,ht'⟩ := ht
  let m := fun j : Point δ => (j,n+1)
  have hp (x) : #(Point δ) < rowArray k x :=
    (h.size x.1).trans (base_lt_horizontalRow k x.2 x.1)
  refine ⟨U.pushforward m,hu.pushforward m,?_,
    (readout_tcf_iff m (rowArray_regular h.aleph) hp hu τ).mpr ht'⟩
  intro hn'
  exact ((hu.pushforward m).small_iff_not_eventually _).mp hn'
    (show U.Eventually (fun j => m j ∈ columnMenu S a) from
      U.eventually_mono ((hu.small_or_compl_small _).resolve_left hs)
        (fun _ hj => ⟨hj,Or.inr (Nat.lt_succ_of_le hn)⟩))

theorem CutRowData.support_regular (h : CutRowData k μ G C)
    {A : Set (Point δ × ℕ)} (ht : OnSupport (rowArray k) A τ) : τ.IsRegular := by
  obtain ⟨_,hu,_,ht'⟩ := ht
  exact true_length_regular (rowArray_regular h.aleph) hu.1 ht'

end ColumnMenuSpectrum

section ColumnMixedHole

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem MissesColumn.mixed_hole (v : MissesColumn k G S T a)
    (h : CutRowData k μ G C) (r : NestedTrace k μ G T b)
    (hi : i ∈ T) (ht : OnSupport (rowArray k) (columnMenu S a) τ) :
    τ ∉ Icc (finStep (k i) (b+1)) (horizontalRow k 0 i) := by
  rintro ⟨hl,hu⟩
  rcases hu.eq_or_lt with he|hl'
  · exact v.spectral h hi ht ((h.system.generates _).fiber (rowArray_regular h.aleph)
      (rowArray_progressive h.aleph h.size) (i := (i,0)) rfl) he.symm
  have hb : τ < omegaStep (k i) := lt_of_le_of_ne (Order.lt_succ_iff.mp hl')
    (fun he => (omegaStep_singular (h.aleph i)).not_isRegular (he ▸ h.support_regular ht))
  obtain ⟨m,hm⟩ := below_omegaStep hb
  obtain ⟨s,hs⟩ := mem_finStep_interval ((lt_finStep_succ _ b).trans_le hl) hm.le
  have hbs := Nat.le_of_succ_le_succ ((finStep_strictMono _).le_iff_le.mp (hl.trans_eq hs))
  exact v.spectral h hi ht (r.tail i hi s.val hbs) hs.symm

theorem MissesColumn.pure_hole (v : MissesColumn k G S T a)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (w : NestedTrace k μ G E d) (r : NestedTrace k μ G T b)
    (hs : S ⊆ E) (hi : i ∈ T) (hn : a ≤ n) (hb : b ≤ n)
    (ht : OnSupport (horizontalRow k (n+1)) S τ) :
    τ ∉ Ico (k i) (finStep (omegaStep (k i)) (n+1)) := by
  rintro ⟨hl,hu⟩
  have hw := h.menu_row hn ht
  have hlt : k i < τ := lt_of_le_of_ne hl (fun he =>
    (r.singular _ hi).not_isRegular (he.symm ▸ h.support_regular hw))
  have ho : omegaStep (k i) < μ :=
    (Order.lt_succ _).trans (r.toTracePlateau.small_entry h hd (i,0))
  obtain ⟨m,hm,he⟩ := finite_level_of_row (r.singular _ hi) hlt hu
    (w.rows n τ (hu.trans (finStep_lt ho h.singular _)) (ht.mono hs))
  exact v.spectral h hi hw (r.tail _ hi m (hb.trans hm)) he.symm

end ColumnMixedHole

end InfinitaryCombinatorics.PCF
