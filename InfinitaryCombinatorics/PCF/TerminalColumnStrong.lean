import InfinitaryCombinatorics.PCF.CommonMenuBound

/-!
# The two arbitrary-height spectra below the summit can be separated on stationary refinements
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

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
    stationary_inter_isClub hco hA' (isClub_Ici _),stationary_inter_isClub hco hB' (isClub_Ici _),
    a,hN,h0,ha,hb,v.restrict inter_subset_left,u.restrict inter_subset_left,hl,hm,?_⟩
  exact fun _ hτ hx hy => hl _ hτ hx (hy.mono (fun _ hv =>
    ⟨ht (hB hv.1.1).1,hv.2.imp_right fun h' => hb.trans_lt h'⟩))

end InfinitaryCombinatorics.PCF
