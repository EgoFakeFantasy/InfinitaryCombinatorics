import InfinitaryCombinatorics.PCF.Sh805.ColumnMenus

/-!
# Uniform separation for two terminal columns

Thinning preserves the original menu threshold. Separation is not
a contradiction without an additional transfer.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section NestedCarrierCap

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem NestedTrace.carrier_cap (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    {A : Set (Point δ × ℕ)} {x : Point δ × ℕ} (hA : A ⊆ columnMenu E d)
    (hx : rowArray k x < μ) (ht : OnSupport (rowArray k) A (rowArray k x)) :
    ∃ i ∈ E, x ∈ G (horizontalRow k 0 i) := by
  obtain ⟨s,hs⟩ := he _ hx
  obtain ⟨i,hi,hsi⟩ := stationary_isCofinal w.stationary s
  refine ⟨i,hi,?_⟩
  apply (h.system.closed _).subset
  rcases ht.split {y | y.1 < i} with hl|hl
  · exact hl.mono (fun y hy => w.whole_cap h hi (S := E ∩ Iio i) Subset.rfl
      le_rfl ⟨⟨(hA hy.1).1,hy.2⟩,(hA hy.1).2⟩)
  obtain ⟨y,hy,hv⟩ := hl.lower (rowArray_regular h.aleph)
  have hiy : i ≤ y.1 := le_of_not_gt hy.2
  exact ((hs.trans_le (h.strict.monotone (hsi.trans hiy))).not_ge
    ((base_lt_horizontalRow k y.2 y.1).le.trans hv)).elim

theorem MissesColumn.carrier_disjoint (v : MissesColumn k G S T a)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (r : NestedTrace k μ G T b) (ht : OnSupport (rowArray k) (columnMenu S a) τ)
    (hc : τ ∈ range (rowArray k)) :
    ¬ OnSupport (rowArray k) (columnMenu T b) τ := by
  rintro hu
  obtain ⟨x,rfl⟩ := hc
  obtain ⟨i,hi,he'⟩ := r.carrier_cap h he Subset.rfl (r.toTracePlateau.small_entry h hd x) hu
  exact v.spectral h hi ht he' rfl

end NestedCarrierCap

section AllLateColumnGap

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem MissesColumn.all_late (v : MissesColumn k G S T a)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (w : NestedTrace k μ G E d) (r : NestedTrace k μ G T b)
    (hs : S ⊆ E) (hi : i ∈ T) (hb : b ≤ a) (hω : 0 < a)
    (u : CutLaw S i U) (hn : a ≤ n)
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) U) (length τ)) :
    finStep (omegaStep (k i)) (n+1) ≤ τ := by
  by_contra! hl
  have hh := (h.short_hat_iff w.toTracePlateau hd (u.enlarge hs) (hω.trans_le hn) ht
    (fun t ht' => r.tail _ hi _ ((hb.trans hn).trans ht'))).mp hl
  apply u.ultra.1.not_eventually_false
  exact U.eventually_mono (U.eventually_and u.sites hh) fun j hj =>
    v i hi (j,n+1) ⟨hj.1.1,Or.inr (Nat.lt_succ_of_le hn)⟩ hj.2

theorem TerminalColumnPair.full_read (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (v : MissesColumn k G S T a) (hs : S ⊆ E) (hi : i ∈ T ∩ D)
    (ha : d ≤ a) (hb : b ≤ a) (hω : 0 < a)
    (u : CutLaw S i U) : FullRowsOn k U i a (p i) := by
  obtain ⟨_,x⟩ := z.left_read
  have ht := x.read z.left h (u.enlarge hs)
  refine ⟨ht,(z.exact h hi).2.1,fun n hn => ?_⟩
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := horizontalRow k (n+1))
    (fun j => rowArray_regular h.aleph (j,n+1)) u.ultra
  exact ⟨ν,z.left.toTracePlateau.pure_le_terminal h.aleph h.size h.system
    (u.enlarge hs) ht (ha.trans hn) hv,hv,v.all_late h hd z.left z.right hs hi.1 hb hω u hn hv⟩

end AllLateColumnGap

section TwoSidedColumnGap

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

structure ColumnGap (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (S T D : Set (Point δ)) (a : ℕ) (p : Point δ → Cardinal.{u}) : Prop where
  misses : MissesColumn k G S T a
  mixed : ∀ i ∈ T, ∀ τ, OnSupport (rowArray k) (columnMenu S a) τ →
    τ ∉ Icc (finStep (k i) (a+1)) (horizontalRow k 0 i)
  pure : ∀ i ∈ T, ∀ n ≥ a, ∀ τ, OnSupport (horizontalRow k (n+1)) S τ →
    τ ∉ Ico (k i) (finStep (omegaStep (k i)) (n+1))
  full : ∀ i ∈ T ∩ D, ∀ U, CutLaw S i U → FullRowsOn k U i a (p i)

theorem MissesColumn.raise (v : MissesColumn k G S T a) (hn : a ≤ n) :
    MissesColumn k G S T n := by
  intro i hi x hx
  exact v i hi x ⟨hx.1,hx.2.imp_right fun h => hn.trans_lt h⟩

theorem TerminalColumnPair.gap (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (v : MissesColumn k G S T a)
    (hs : S ⊆ E) (ha : d ≤ a) (hb : b ≤ a) (hω : 0 < a) :
    ColumnGap k G S T D a p := by
  refine ⟨v,?_,fun i hi n hn _ ht => v.pure_hole h hd z.left z.right hs hi hn (hb.trans hn) ht,
    fun i hi _ u => z.full_read h hd v hs hi ha hb hω u⟩
  rintro i hi τ ht ⟨hl,hu⟩
  exact v.mixed_hole h z.right hi ht
    ⟨((finStep_strictMono _).monotone (Nat.succ_le_succ hb)).trans hl,hu⟩

end TwoSidedColumnGap

section UniformColumnExchange

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TerminalColumnPair.exchange (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hs : S ⊆ E) (hS : PcfProject.Stationary S)
    (ht : H ⊆ T) (hH : PcfProject.Stationary H) (N : ℕ) :
    ∃ A ⊆ S ∩ D, ∃ B ⊆ H ∩ D, PcfProject.Stationary A ∧ PcfProject.Stationary B ∧
      ∃ a ≥ N, 0 < a ∧ d ≤ a ∧ b ≤ a ∧
        ColumnGap k G A T D a p ∧ ColumnGap k G B E D a q := by
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  let n := max (max d b) (max 1 N)
  obtain ⟨A,hA,ha,l,hl,v⟩ := z.uniform h hd (inter_subset_left.trans hs)
    (stationary_inter_isClub hco hS z.club) n
  obtain ⟨B,hB,hb,m,hm,w⟩ := z.swap.uniform h hd (inter_subset_left.trans ht)
    (stationary_inter_isClub hco hH z.club) l
  have hn : n ≤ m := hl.trans hm
  have hd' := (le_max_left d b).trans ((le_max_left _ _).trans hn)
  have hb' := (le_max_right d b).trans ((le_max_left _ _).trans hn)
  have hx := (le_max_right (max d b) (max 1 N)).trans hn
  have h1 : 0 < m := (le_max_left _ _).trans hx
  exact ⟨A,hA,B,hB,ha,hb,m,(le_max_right _ _).trans hx,h1,hd',hb',
    z.gap h hd (v.raise hm) (hA.trans (inter_subset_left.trans hs)) hd' hb' h1,
    z.swap.gap h hd w (hB.trans (inter_subset_left.trans ht)) hb' hd' h1⟩

end UniformColumnExchange

section CommonMenuSum

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem CutRowData.menu_sum (h : CutRowData k μ G C) (u : U.IsUltrafilterDual)
    (hA : ∀ j, OnSupport (rowArray k) (columnMenu S a) (A j))
    (ht : HasTrueCofinality (frame A U) (length τ))
    (hv : U.Eventually (fun j => A j < k i)) :
    OnSupport (rowArray k) (columnMenu (S ∩ Iio i) a) τ := by
  classical
  have hr := rowArray_regular h.aleph
  have hy (j) : ∃ V : Ideal (Point δ × ℕ), V.IsUltrafilterDual ∧
      V.Eventually (· ∈ (columnMenu S a ∩ {x | rowArray k x ≤ A j} : Set (Point δ × ℕ))) ∧
      HasTrueCofinality (frame (rowArray k) V) (length (A j)) := by
    obtain ⟨V,hV,hs,ht'⟩ := (hA j).truncate hr
    exact ⟨V,hV,(hV.small_or_compl_small _).resolve_left hs,ht'⟩
  choose V hV he hT using hy
  have hp (x) : #(Point δ) < rowArray k x :=
    (h.size x.1).trans (base_lt_horizontalRow k x.2 x.1)
  refine ⟨U.fubini V,u.fubini V hV,?_,fubini_tcf hr hp V hV hT u ht⟩
  intro hn
  apply ((u.fubini V hV).small_iff_not_eventually _).mp hn
  apply (Ideal.fubini_eventually_iff _ _ _).mpr
  apply U.eventually_mono hv
  intro j hj
  apply (V j).eventually_mono (he j)
  intro x hx
  have he' := (base_lt_horizontalRow k x.2 x.1).trans_le (show rowArray k x ≤ A j from hx.2)
  exact ⟨⟨hx.1.1,h.strict.lt_iff_lt.mp (he'.trans hj)⟩,hx.1.2⟩

theorem CutRowData.block_carrier (h : CutRowData k μ G C)
    (ht : τ.IsRegular) (hl : k i < τ) (hu : τ ≤ horizontalRow k 0 i) :
    τ ∈ range (rowArray k) := by
  rcases hu.eq_or_lt with he|hu'
  · exact ⟨(i,0),he.symm⟩
  have hb : τ < omegaStep (k i) := lt_of_le_of_ne (Order.lt_succ_iff.mp hu')
    (fun he => (omegaStep_singular (h.aleph i)).not_isRegular (he ▸ ht))
  obtain ⟨m,hm⟩ := below_omegaStep hb
  obtain ⟨s,hs⟩ := mem_finStep_interval hl hm.le
  exact ⟨(i,s.val+1),hs.symm⟩

end CommonMenuSum

section CommonMenuBound

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem NestedTrace.common_cofinal (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hs : S ⊆ E) (ha : d ≤ a)
    (hc : ∀ j, ∃ ν < μ, k j < ν ∧
      OnSupport (rowArray k) (columnMenu S a) ν ∧ OnSupport (rowArray k) (columnMenu T b) ν) :
    ∃ τ ∈ range (rowArray k), OnSupport (rowArray k) (columnMenu S a) τ ∧
      OnSupport (rowArray k) (columnMenu T b) τ := by
  classical
  let _ := point_nonempty hd
  let _ := Cardinal.noMaxOrder hd.aleph0_le
  choose A hA hA' hp hq using hc
  choose t ht using fun j => he _ (hA j)
  obtain ⟨F,hF,hf⟩ := club_closed_below hd h.uncountable t
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  obtain ⟨i,hi,hcl,hl⟩ := w.stationary _
    (hF.inter hco (strictLimitPoints_isClub hco (stationary_isCofinal w.stationary)))
  obtain ⟨U,u⟩ := prefix_cut_exists hl
  have hr (j) := h.support_regular (hp j)
  obtain ⟨τ,hτ,ht'⟩ := ultra_tcf_indexed hr u.ultra
  have hv : U.Eventually (fun j => A j < k i) :=
    U.eventually_mono u.sites fun j hj => (ht j).trans (h.strict (hf i hcl j hj.2))
  have hs' := h.menu_sum u.ultra hp ht' hv
  have ht'' := h.menu_sum u.ultra hq ht' hv
  have hi' := isSuccLimit_of_mem_strictLimitPoints_univ (strictLimitPoints_mono (subset_univ _) hl)
  have hlo := u.lower h.continuous h.strict hi' (w.singular i hi) hr hA' ht'
  have hhi := w.whole_upper (S := S ∩ Iio i) h hi (fun _ hj => ⟨hs hj.1,hj.2⟩) ha hs'
  exact ⟨τ,h.block_carrier hτ hlo hhi,hs'.mono (fun _ hx => ⟨hx.1.1,hx.2⟩),
    ht''.mono (fun _ hx => ⟨hx.1.1,hx.2⟩)⟩

theorem MissesColumn.common_bound (v : MissesColumn k G S T a)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : NestedTrace k μ G E d) (r : NestedTrace k μ G T b) (hs : S ⊆ E) (ha : d ≤ a) :
    ∃ l, ∀ τ < μ, OnSupport (rowArray k) (columnMenu S a) τ →
      OnSupport (rowArray k) (columnMenu T b) τ → τ ≤ k l := by
  by_contra! hn
  obtain ⟨_,hc,hu,hv⟩ := w.common_cofinal h hd he hs ha
    (fun j => by
      obtain ⟨ν,hν,hp,hq,hl⟩ := hn j
      exact ⟨ν,hν,hl,hp,hq⟩)
  exact v.carrier_disjoint h hd he r hu hc hv

end CommonMenuBound

section TerminalColumnStrong

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

def MenuApart (k : Point δ → Cardinal.{u}) (S H : Set (Point δ)) (a b : ℕ)
    (μ : Cardinal.{u}) : Prop :=
  ∀ τ < μ, OnSupport (rowArray k) (columnMenu S a) τ →
    ¬ OnSupport (rowArray k) (columnMenu H b) τ

theorem MissesColumn.disjoint_tail (v : MissesColumn k G S T a)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : NestedTrace k μ G E d) (r : NestedTrace k μ G T b) (hs : S ⊆ E) (ha : d ≤ a) :
    ∃ l, MenuApart k (S ∩ Ici l) T a b μ := by
  obtain ⟨l,hl⟩ := v.common_bound h hd he w r hs ha
  refine ⟨l,fun τ hτ hS hT => ?_⟩
  obtain ⟨x,hx,ht⟩ := hS.lower (rowArray_regular h.aleph)
  have hle := hl _ hτ (hS.mono (fun _ hy => ⟨hy.1.1,hy.2⟩)) hT
  exact (h.strict.monotone (show l ≤ x.1 from hx.1.2)).not_gt
    ((base_lt_horizontalRow k x.2 x.1).trans_le (ht.trans hle))

theorem ColumnGap.restrict (v : ColumnGap k G S T D a p) (he : H ⊆ S) :
    ColumnGap k G H T D a p :=
  ⟨fun i hi x hx => v.misses i hi x ⟨he hx.1,hx.2⟩,
    fun i hi τ ht => v.mixed i hi τ (ht.mono (fun _ hx => ⟨he hx.1,hx.2⟩)),
    fun i hi n hn τ ht => v.pure i hi n hn τ (ht.mono he),
    fun i hi _ u => v.full i hi _ (u.enlarge he)⟩

theorem TerminalColumnPair.strong (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hs : S ⊆ E) (hS : PcfProject.Stationary S)
    (ht : H ⊆ T) (hH : PcfProject.Stationary H) (N : ℕ) :
    ∃ A ⊆ S ∩ D, ∃ B ⊆ H ∩ D, PcfProject.Stationary A ∧ PcfProject.Stationary B ∧
      ∃ a ≥ N, 0 < a ∧ d ≤ a ∧ b ≤ a ∧
        ColumnGap k G A T D a p ∧ ColumnGap k G B E D a q ∧
        MenuApart k A T a b μ ∧ MenuApart k B E a d μ ∧ MenuApart k A B a a μ := by
  obtain ⟨A,hA,B,hB,hA',hB',a,hN,h0,ha,hb,v,u⟩ := z.exchange h hd hs hS ht hH N
  obtain ⟨l,hl⟩ := v.misses.disjoint_tail h hd he z.left z.right (hA.trans (inter_subset_left.trans hs)) ha
  obtain ⟨m,hm⟩ := u.misses.disjoint_tail h hd he z.right z.left (hB.trans (inter_subset_left.trans ht)) hb
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  refine ⟨A ∩ Ici l,inter_subset_left.trans hA,B ∩ Ici m,inter_subset_left.trans hB,
    stationary_inter_isClub hco hA' (PcfProject.isClub_Ici _),stationary_inter_isClub hco hB' (PcfProject.isClub_Ici _),
    a,hN,h0,ha,hb,v.restrict inter_subset_left,u.restrict inter_subset_left,hl,hm,?_⟩
  exact fun _ hτ hx hy => hl _ hτ hx (hy.mono (fun _ hv =>
    ⟨ht (hB hv.1.1).1,hv.2.imp_right fun h' => hb.trans_lt h'⟩))

end TerminalColumnStrong

end InfinitaryCombinatorics.PCF
